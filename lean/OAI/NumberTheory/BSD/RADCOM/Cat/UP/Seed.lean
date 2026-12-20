module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Algebra
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Seed
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Building rank ultraproducts via seeds
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Build

/-!
We build a seed for the Barr simulation:
object labels are fitting families modulo eventual equality; arrows for
seeding are also modulo eventual equality, i.e. genuine ultraproduct
arrows (a further quotient on arrows, and more arrows, appear in the
later simulation). Seed cuts are cut families modulo vanishing distance
on a given host. The seed valuation is ultralimit length. Next file uses
simulation to conclude.
-/

open Builder

/-! ## Object labels -/

section
variable {ι : Type*} (U : Ultrafilter ι) {α : ι → Type*}

def aeSetoid : Setoid (∀ i, α i) where
  r x y := ∀ᶠ i in (U : Filter ι), x i = y i
  iseqv := {
    refl := fun _ => .of_forall fun _ => rfl
    symm := fun h => h.mono fun _ => Eq.symm
    trans := fun h k => (h.and k).mono fun _ p => p.1.trans p.2
  }

/-- Canonical representatives modulo eventual equality. -/
def normAE (x : ∀ i, α i) : ∀ i, α i :=
  (Quotient.mk (aeSetoid U) x).out

theorem normAE_eq (x : ∀ i, α i) :
    ∀ᶠ i in (U : Filter ι), normAE U x i = x i :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (aeSetoid U) x))

theorem normAE_congr {x y : ∀ i, α i} (h : ∀ᶠ i in (U : Filter ι), x i = y i) :
    normAE U x = normAE U y :=
  congrArg Quotient.out (Quotient.sound h)

theorem normAE_twice (x : ∀ i, α i) : normAE U (normAE U x) = normAE U x :=
  normAE_congr U (normAE_eq U x)

end

variable {ι : Type 1} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

variable (U C) in
structure Obj where
  rep : ∀ i, (C i).Ob
  fits : Fits U rep
  norm : normAE U rep = rep

variable {x y : Obj U C}

theorem Obj.ext (h : ∀ᶠ i in (U : Filter ι), x.rep i = y.rep i) : x = y := by
  have e := x.norm.symm.trans ((normAE_congr U h).trans y.norm)
  cases x; cases y; cases e; rfl

def obj (hx : Fits U X) : Obj U C :=
  ⟨normAE U X, hx.congr ((normAE_eq U X).mono fun _ => Eq.symm), normAE_twice ..⟩

theorem rep_obj (hx : Fits U X) : ∀ᶠ i in (U : Filter ι), (obj hx).rep i = X i :=
  normAE_eq ..

instance : Zero (Obj U C) := ⟨obj fits_zero⟩

def plus (x y : Obj U C) : Obj U C := obj (x.fits.plus y.fits)

theorem rep_plus (x y : Obj U C) :
    ∀ᶠ i in (U : Filter ι), (plus x y).rep i = x.rep i ⊞ y.rep i :=
  rep_obj ..

/-! ## Wires -/

structure Wire (x y : Obj U C) where
  rep : ∀ i, (C i).Arr
  host : ∀ᶠ i in (U : Filter ι), rep i :ₒ x.rep i ⟶ y.rep i
  norm : normAE U rep = rep

theorem Wire.ext {u v : Wire x y} (h : ∀ᶠ i in (U : Filter ι), u.rep i = v.rep i) :
    u = v := by
  have e := u.norm.symm.trans ((normAE_congr U h).trans v.norm)
  cases u; cases v; cases e; rfl

def wire (h : ∀ᶠ i in (U : Filter ι), f i :ₒ x.rep i ⟶ y.rep i) : Wire x y where
  rep := normAE U f
  host := by filter_upwards [h,normAE_eq U f] with i hi e; rwa [e]
  norm := normAE_twice ..

theorem rep_wire (h : ∀ᶠ i in (U : Filter ι), f i :ₒ x.rep i ⟶ y.rep i) :
    ∀ᶠ i in (U : Filter ι), (wire h).rep i = f i :=
  normAE_eq ..

instance : Zero (Wire x y) :=
  ⟨wire (f := fun i => (x.rep i).zero (y.rep i)) (.of_forall fun _ => ⟨rfl,rfl⟩)⟩

instance : Add (Wire x y) :=
  ⟨fun u v => wire (f := fun i => u.rep i + v.rep i)
    (u.host.mono fun _ p => by wt)⟩

instance : Neg (Wire x y) :=
  ⟨fun u => wire (f := fun i => -u.rep i) (u.host.mono fun _ p => by wt)⟩

theorem rep_zero (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (0 : Wire x y).rep i = (x.rep i).zero (y.rep i) :=
  rep_wire _

theorem rep_add (u v : Wire x y) :
    ∀ᶠ i in (U : Filter _), (u + v).rep i = u.rep i + v.rep i :=
  rep_wire _

theorem rep_neg (u : Wire x y) :
    ∀ᶠ i in (U : Filter _), (-u).rep i = -u.rep i :=
  rep_wire _

open Arr Ob

instance : AddCommGroup (Wire x y) where
  add_assoc u v w := Wire.ext (by
    filter_upwards [rep_add (u+v) w, rep_add u (v+w), rep_add u v, rep_add v w,
      u.host,v.host,w.host] with i p q r s a b c
    rwₒ [p,q,r,s,add_assoc_of])
  add_comm u v := Wire.ext (by
    filter_upwards [rep_add u v,rep_add v u,u.host,v.host] with i p q a b
    rwₒ [p,q,add_comm_of])
  add_zero u := Wire.ext (by
    filter_upwards [rep_add u 0,rep_zero x y] with i p q
    rw [p,q,add_zero_arr])
  zero_add u := Wire.ext (by
    filter_upwards [rep_add 0 u,rep_zero x y,u.host] with i p q a
    rwₒ [p,q,add_comm_of,add_zero_arr])
  neg_add_cancel u := Wire.ext (by
    filter_upwards [rep_add (-u) u,rep_neg u,rep_zero x y,u.host] with i p q r a
    rwₒ [p,q,r,add_comm_of,add_neg_arr,a.src,a.tgt])
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem rep_sub (u v : Wire x y) :
    ∀ᶠ i in (U : Filter _), (u - v).rep i = u.rep i - v.rep i := by
  filter_upwards [rep_add u (-v),rep_neg v] with i p q
  rw [sub_eq_add_neg,p,q]; rfl

def ident (x : Obj U C) : Wire x x :=
  wire (f := fun i => (x.rep i).id) (.of_forall fun _ => by wt)

def comp {z} (v : Wire y z) (u : Wire x y) : Wire x z :=
  wire (f := fun i => v.rep i ⊚ u.rep i)
    ((v.host.and u.host).mono fun _ h => h.1.comp h.2)

theorem rep_ident (x : Obj U C) :
    ∀ᶠ i in (U : Filter _), (ident x).rep i = (x.rep i).id :=
  rep_wire _

theorem rep_comp {z} (v : Wire y z) (u : Wire x y) :
    ∀ᶠ i in (U : Filter _), (comp v u).rep i = v.rep i ⊚ u.rep i :=
  rep_wire _

def inl (x y : Obj U C) : Wire x (plus x y) :=
  wire (f := fun i => (x.rep i).inl (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; wt)

theorem rep_inl (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (inl x y).rep i = (x.rep i).inl (y.rep i) :=
  rep_wire _

def inr (x y : Obj U C) : Wire y (plus x y) :=
  wire (f := fun i => (x.rep i).inr (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; wt)

theorem rep_inr (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (inr x y).rep i = (x.rep i).inr (y.rep i) :=
  rep_wire _

def fst (x y : Obj U C) : Wire (plus x y) x :=
  wire (f := fun i => (x.rep i).fst (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; wt)

theorem rep_fst (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (fst x y).rep i = (x.rep i).fst (y.rep i) :=
  rep_wire _

def snd (x y : Obj U C) : Wire (plus x y) y :=
  wire (f := fun i => (x.rep i).snd (y.rep i))
    ((rep_plus x y).mono fun _ h => by rw [h]; wt)

theorem rep_snd (x y : Obj U C) :
    ∀ᶠ i in (U : Filter _), (snd x y).rep i = (x.rep i).snd (y.rep i) :=
  rep_wire _

variable (U C) in
def preadd : Preadd (Obj U C) Wire where
  id := ident
  comp := comp
  plus := plus
  inl := inl
  inr := inr
  fst := fst
  snd := snd
  id_comp {_ y} u := Wire.ext (by
    filter_upwards [rep_comp (ident y) u, rep_ident y, u.host] with i p q a
    rwₒ [p,q,id_comp])
  comp_id {x _} u := Wire.ext (by
    filter_upwards [rep_comp u (ident x), rep_ident x, u.host] with i p q a
    rwₒ [p,q,comp_id])
  comp_assoc w v u := Wire.ext (by
    filter_upwards [rep_comp (comp w v) u,rep_comp w (comp v u),rep_comp w v,
      rep_comp v u] with i p q r s
    rw [p,q,r,s,comp_assoc])
  comp_add w u v := Wire.ext (by
    filter_upwards [rep_comp w (u+v),rep_add (comp w u) (comp w v),rep_add u v,rep_comp w u,
      rep_comp w v,u.host,v.host] with i p q r s t a b
    rwₒ [p,q,r,s,t,comp_add])
  add_comp u v w := Wire.ext (by
    filter_upwards [rep_comp (u+v) w,rep_add (comp u w) (comp v w),rep_add u v,rep_comp u w,
      rep_comp v w,u.host,v.host] with i p q r s t a b
    rwₒ [p,q,r,s,t,add_comp])
  fst_inl x y := Wire.ext (by
    filter_upwards [rep_comp (fst x y) (inl x y),rep_fst x y,rep_inl x y,
      rep_ident x] with i p q r s
    rw [p,q,r,s,fst_inl])
  fst_inr x y := Wire.ext (by
    filter_upwards [rep_comp (fst x y) (inr x y),rep_fst x y,rep_inr x y,
      rep_zero y x] with i p q r s
    rw [p,q,r,s,fst_inr])
  snd_inl x y := Wire.ext (by
    filter_upwards [rep_comp (snd x y) (inl x y),rep_snd x y,rep_inl x y,
      rep_zero x y] with i p q r s
    rw [p,q,r,s,snd_inl])
  snd_inr x y := Wire.ext (by
    filter_upwards [rep_comp (snd x y) (inr x y),rep_snd x y,rep_inr x y,
      rep_ident y] with i p q r s
    rw [p,q,r,s,snd_inr])
  biprod x y := Wire.ext (by
    filter_upwards [rep_add (comp (inl x y) (fst x y)) (comp (inr x y) (snd x y)),
      rep_comp (inl x y) (fst x y),rep_comp (inr x y) (snd x y),rep_inl x y,rep_inr x y,
      rep_fst x y,rep_snd x y,rep_ident (plus x y),rep_plus x y] with i a b c d e p q r s
    rw [a,b,c,d,e,p,q,r,s,inl_fst_add_inr_snd])

/-! ## Seed cuts at a label

Use arbitrary cut families as presentations. At each label x we
have a bounded valuation v on this lattice; lengths are ultralimits
of lengths after restricting to x. Quotient by distance zero to
obtain the cuts at x.
-/

abbrev CutFam (C : ι → Sheet) := ∀ i, (C i).Cut

local notation "Families" => CutFam C
variable (x)

theorem exists_length (A : Families) :
    ∃ l, Tendsto (fun i => len (A i ⊓ (x.rep i).full)) U (𝓝 l) := by
  obtain ⟨b,h⟩ := x.fits
  obtain ⟨l,-,t⟩ := (isCompact_Icc (a := 0) (b := b)).ultrafilter_le_nhds
    (U.map fun i => len (A i ⊓ (x.rep i).full))
    (le_principal_iff.mpr (h.mono fun _ hi => ⟨Cut.len_nonneg _,(len_mono inf_le_right).trans hi⟩))
  exact ⟨l,t⟩

def v : Val Families where
  eval A := (exists_length x A).choose
  mono A B h := le_of_tendsto_of_tendsto' (exists_length x A).choose_spec
    (exists_length x B).choose_spec (fun i => len_mono (inf_le_inf (h i) le_rfl))
  add A B :=
    tendsto_nhds_unique
      ((exists_length x (A ⊓ B)).choose_spec.add (exists_length x (A ⊔ B)).choose_spec)
      (((exists_length x A).choose_spec.add (exists_length x B).choose_spec).congr
        (fun i => by rw [← len_val,Pi.inf_apply,Pi.sup_apply,Cut.sup_inf_full_distrib,
          inf_inf_inf_comm,inf_idem]))

theorem tendsto_v (A : Families) :
    Tendsto (fun i => len (A i ⊓ (x.rep i).full)) U (𝓝 (v x A)) :=
  (exists_length x A).choose_spec

theorem tendsto_gap (A B : Families) :
    Tendsto (fun i => gap (A i ⊓ (x.rep i).full) (B i ⊓ (x.rep i).full))
      U (𝓝 ((v x).gap A B)) :=
  ((tendsto_v x A).sub (tendsto_v x (A ⊓ B))).congr fun _ => by
    rw [gap_eq,inf_inf_inf_comm,inf_idem,Pi.inf_apply]

/-- Quotient lattice as an image (principal lower sets). -/
def Cell : Type 1 :=
  Set.range (fun A : Families => {B | (v x).gap B A = 0})

instance : PartialOrder (Cell x) := by unfold Cell; infer_instance

def piece (A : Families) : Cell x := ⟨_,A,rfl⟩

theorem piece_le : piece x A ≤ piece x B ↔ (v x).gap A B = 0 := by
  change (∀ ⦃D⦄, (v x).gap D A = 0 → (v x).gap D B = 0) ↔ _
  refine ⟨fun h => h ((v x).gap_self A), fun h D k =>
    le_antisymm (((v x).gap_triangle D A B).trans ?_) ((v x).gap_nonneg ..)⟩
  simp [k,h]

theorem piece_surj : Function.Surjective (piece x) :=
  fun ⟨_,A,e⟩ => ⟨A,Subtype.ext e⟩

theorem piece_mono : Monotone (piece x) :=
  fun _ _ h => (piece_le x).mpr ((v x).gap_of_le h)

theorem piece_lub (A B : Families) :
    IsLUB {piece x A, piece x B} (piece x (A ⊔ B)) := by
  constructor
  · rintro _ (rfl|rfl)
    · exact piece_mono x le_sup_left
    · exact piece_mono x le_sup_right
  · intro d h
    obtain ⟨D,rfl⟩ := piece_surj x d
    have t := (v x).gap_sup_le A B D D
    rw [sup_idem, (piece_le x).mp (h (.inl rfl)),
      (piece_le x).mp (h (.inr rfl)), add_zero] at t
    exact (piece_le x).mpr (le_antisymm t ((v x).gap_nonneg ..))

theorem piece_glb (A B : Families) :
    IsGLB {piece x A, piece x B} (piece x (A ⊓ B)) := by
  constructor
  · rintro _ (rfl|rfl)
    · exact piece_mono x inf_le_left
    · exact piece_mono x inf_le_right
  · intro d h
    obtain ⟨D,rfl⟩ := piece_surj x d
    have t := (v x).gap_inf_le D D A B
    rw [inf_idem, (piece_le x).mp (h (.inl rfl)),
      (piece_le x).mp (h (.inr rfl)), add_zero] at t
    exact (piece_le x).mpr (le_antisymm t ((v x).gap_nonneg ..))

variable {x} in
def out (a : Cell x) : Families := (piece_surj x a).choose

@[simp] theorem piece_out (a : Cell x) : piece x (out a) = a := (piece_surj x a).choose_spec

instance : Lattice (Cell x) :=
  Lattice.ofIsLUBofIsGLB
    (fun a b => piece x (out a ⊔ out b))
    (fun a b => piece x (out a ⊓ out b))
    (fun a b => by simpa only [piece_out] using piece_lub x (out a) (out b))
    (fun a b => by simpa only [piece_out] using piece_glb x (out a) (out b))

theorem piece_inf (A B : Families) : piece x (A ⊓ B) = piece x A ⊓ piece x B :=
  (piece_glb x A B).unique isGLB_pair

theorem piece_sup (A B : Families) : piece x (A ⊔ B) = piece x A ⊔ piece x B :=
  (piece_lub x A B).unique isLUB_pair

theorem piece_mono' (h : ∀ᶠ i in (U : Filter _), A i ⊓ (x.rep i).full ≤ B i) :
    piece x A ≤ piece x B :=
  (piece_le x).mpr (tendsto_nhds_unique (tendsto_gap x A B)
    (tendsto_const_nhds.congr' (h.mono fun _ p => (gap_of_le (le_inf p inf_le_right)).symm)))

instance : BoundedOrder (Cell x) where
  bot := piece x ⊥
  top := piece x (fun i => (x.rep i).full)
  bot_le a := (piece_mono x bot_le).trans_eq (piece_out x a)
  le_top a := (piece_out x a).symm.trans_le (piece_mono' x (.of_forall fun _ => inf_le_right))

theorem piece_congr (h : ∀ᶠ i in (U : Filter _), A i = B i) :
    piece x A = piece x B :=
  le_antisymm
    (piece_mono' x (h.mono fun _ e => inf_le_left.trans_eq e))
    (piece_mono' x (h.mono fun _ e => inf_le_left.trans_eq e.symm))

theorem piece_clip (A : Families) :
    piece x (fun i => A i ⊓ (x.rep i).full) = piece x A :=
  le_antisymm (piece_mono x (fun _ => inf_le_left))
    (piece_mono' x (.of_forall fun _ => le_rfl))

theorem piece_on (a : Cell x) :
    ∃ A : Families, (∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) ∧ piece x A = a :=
  ⟨_,.of_forall fun _ => inf_le_right,(piece_clip x _).trans (piece_out x a)⟩

theorem v_mono (h : piece x A ≤ piece x B) : v x A ≤ v x B :=
  sub_nonpos.mp (((v x).sub_le_gap A B).trans_eq ((piece_le x).mp h))

variable {x} in
def value (a : Cell x) : ℝ := v x (out a)

theorem value_piece (A : Families) : value (piece x A) = v x A :=
  le_antisymm (v_mono x (piece_out x _).le) (v_mono x (piece_out x _).ge)

theorem value_tendsto (h : ∀ᶠ i in (U : Filter _), A i ≤ (x.rep i).full) :
    Tendsto (fun i => len (A i)) U (𝓝 (value (piece x A))) := by
  rw [value_piece]
  exact (tendsto_v x A).congr' (h.mono fun _ p => congrArg len (inf_eq_left.mpr p))

theorem value_strict : StrictMono (value (x := x)) := by
  intro a b h
  obtain ⟨A,rfl⟩ := piece_surj x a
  obtain ⟨B,rfl⟩ := piece_surj x b
  rw [value_piece,value_piece]
  refine lt_of_le_of_ne (v_mono x h.le) (fun e => h.not_ge ((piece_le x).mpr ?_))
  have t := (v x).gap_sub_rev B A
  rwa [(piece_le x).mp h.le, e, sub_self, sub_zero] at t

/-! ## The seed -/

variable {x}

theorem piece_gc (u : Wire x y) (A B : Families) :
    piece y (fun i => (u.rep i).map (A i)) ≤ piece y B ↔
      piece x A ≤ piece x (fun i => (u.rep i).comap (B i)) := by
  rw [piece_le,piece_le]
  refine eq_iff_eq_cancel_right.mpr ?_
  apply tendsto_nhds_unique (tendsto_gap ..)
  refine (tendsto_gap ..).congr' (u.host.mono fun i h => ?_)
  dsimp only
  rw [← h.src,← h.tgt,inf_eq_left.mpr (comap_le_full ..),inf_eq_left.mpr (map_le_full ..),
    ← map_inf_src,gap_map _ inf_le_right,comap_inf_tgt]

def push (u : Wire x y) (a : Cell x) : Cell y :=
  piece y (fun i => (u.rep i).map (out a i))

def pull (u : Wire x y) (b : Cell y) : Cell x :=
  piece x (fun i => (u.rep i).comap (out b i))

theorem push_piece (u : Wire x y) (A : Families) :
    push u (piece x A) = piece y (fun i => (u.rep i).map (A i)) := by
  apply eq_of_forall_ge_iff
  intro b
  obtain ⟨B,rfl⟩ := piece_surj y b
  rw [push,piece_gc,piece_gc,piece_out]

theorem pull_piece (u : Wire x y) (B : Families) :
    pull u (piece y B) = piece x (fun i => (u.rep i).comap (B i)) := by
  apply eq_of_forall_le_iff
  intro a
  obtain ⟨A,rfl⟩ := piece_surj x a
  rw [pull,← piece_gc,← piece_gc,piece_out]

variable (U C) in
def seed : Seed (preadd U C) Cell where
  map := push
  comap := pull
  gc u a b := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    obtain ⟨B,rfl⟩ := piece_surj _ b
    rw [push_piece,pull_piece,piece_gc]
  map_id {x} a := by
    obtain ⟨A,h,rfl⟩ := piece_on x a
    rw [show (preadd U C).id x = ident x from rfl,push_piece]
    apply piece_congr
    filter_upwards [rep_ident x,h] with i p q
    rw [p,Ob.map_id,inf_eq_left.mpr q]
  map_comp v u a := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    rw [show (preadd U C).comp v u = comp v u from rfl,push_piece,push_piece,push_piece]
    exact piece_congr _ ((rep_comp v u).mono fun _ e => by rw [e,Arr.map_comp])
  map_zero x y a := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    rw [push_piece]
    exact piece_congr y (B := ⊥) ((rep_zero x y).mono fun _ e => by rw [e,map_zero_arr]; rfl)
  map_sub u v a := by
    obtain ⟨A,rfl⟩ := piece_surj _ a
    rw [push_piece,push_piece,push_piece,← piece_sup]
    apply piece_mono'
    filter_upwards [rep_sub u v] with i e
    rw [e]
    exact inf_le_left.trans (map_sub_le ..)

theorem modular (a b : Cell x) :
    value (a ⊓ b) + value (a ⊔ b) = value a + value b := by
  obtain ⟨A,rfl⟩ := piece_surj x a
  obtain ⟨B,rfl⟩ := piece_surj x b
  rw [← piece_inf,← piece_sup,value_piece,value_piece,value_piece,value_piece]
  exact (v x).add A B

theorem nullity (u : Wire x y) (a : Cell x) :
    value (push u a) + value (a ⊓ pull u ⊥) = value a := by
  obtain ⟨A,h,rfl⟩ := piece_on x a
  have hm : ∀ᶠ i in (U : Filter _), (u.rep i).map (A i) ≤ (y.rep i).full :=
    u.host.mono fun _ p => by rw [← p.tgt]; exact map_le_full ..
  rw [push_piece,show ⊥ = piece y ⊥ from rfl,pull_piece u ⊥,← piece_inf]
  apply tendsto_nhds_unique
    ((value_tendsto y hm).add (value_tendsto x (h.mono fun _ hi => inf_le_left.trans hi)))
  refine (value_tendsto x h).congr' ?_
  filter_upwards [h,u.host] with i hi p
  exact ((u.rep i).len_map_add (p.src.symm ▸ hi)).symm

theorem rep_zero_obj :
    ∀ᶠ i in (U : Filter _), (0 : Obj U C).rep i = 0 := rep_obj _

theorem top_zero : (⊤ : Cell (0 : Obj U C)) = ⊥ :=
  piece_congr _ (rep_zero_obj.mono fun _ e => by rw [e,Ob.full_zero]; rfl)

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Build
