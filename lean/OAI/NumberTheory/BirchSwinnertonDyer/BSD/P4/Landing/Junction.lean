module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Draught
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Quay
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Connecting the residue to the vertical lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject _root_.CochainComplex CochainComplex

variable {C : Type*} [Category* C] [Abelian C] [HasColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C]

open Rec

variable {D : Type*} [Category* D] [Preadditive D]

namespace Keel
variable {p : ℕ} {K : Keel C D p}
  {X Y Z : D} {A B E : C}
  {x : A ⟶ K.rev.obj X} {y : B ⟶ K.rev.obj Y} {z : E ⟶ K.rev.obj Z}

namespace Tie

def down (a : K.Tie x) (b : K.Tie y) {f : X ⟶ Y} (h : K.Int f) : A ⟶ B :=
  a.iso.hom ≫ MapsTo.restrict h ≫ b.iso.inv

@[reassoc] lemma down_ι (a : K.Tie x) (b : K.Tie y) {f : X ⟶ Y} (h : K.Int f) :
    a.down b h ≫ y = x ≫ K.rev.map f := by
  unfold down
  conv_lhs => rhs; rw [← b.iso_arrow]
  rw [assoc, assoc, Iso.inv_hom_id_assoc, MapsTo.restrict_arrow, reassoc_of% a.iso_arrow]

lemma eq (a : K.Tie x) {f g : B ⟶ A} (e : f ≫ x = g ≫ x) : f = g :=
  have := a.mono
  (cancel_mono _).mp e

end Tie

namespace Sober
variable {s : SumFrame X Y Z}
  (h : K.Sober s) (a : K.Tie x) (b : K.Tie y) (c : K.Tie z)

/-- Transfer a sober frame to identified integral lattices. -/
def frame : SumFrame A B E where
  inl := a.down c h.inl
  inr := b.down c h.inr
  fst := c.down a h.fst
  snd := c.down b h.snd
  inl_fst := by apply a.eq; simp [Tie.down_ι_assoc, Tie.down_ι, ← K.rev.map_comp]
  inl_snd := by apply b.eq; simp [Tie.down_ι_assoc, Tie.down_ι, ← K.rev.map_comp]
  inr_fst := by apply a.eq; simp [Tie.down_ι_assoc, Tie.down_ι, ← K.rev.map_comp]
  inr_snd := by apply b.eq; simp [Tie.down_ι_assoc, Tie.down_ι, ← K.rev.map_comp]
  total := by
    apply c.eq
    simp only [Preadditive.add_comp, assoc, id_comp, Tie.down_ι, Tie.down_ι_assoc, ← K.rev.map_comp]
    rw [← Preadditive.comp_add, ← K.rev.map_add, s.total, K.rev.map_id, comp_id]

@[reassoc] lemma frame_inl :
    (h.frame a b c).inl ≫ z = x ≫ K.rev.map s.inl := a.down_ι c h.inl

@[reassoc] lemma frame_inr :
    (h.frame a b c).inr ≫ z = y ≫ K.rev.map s.inr := b.down_ι c h.inr

end Sober

/-- Transfer ties on two coordinates to their sum. -/
lemma Tie.map (a : K.Tie x) (b : K.Tie y)
    (t : BinSum A B) (s : BinSum X Y) (h : K.Sober s.fixed) :
    K.Tie (X := s.pt) (t.map (s.image K.rev) x y) where
  mono := (BinSum.map_mono_iff ..).mpr ⟨a.mono, b.mono⟩
  wt_eq := by
    rw [BinSum.imageSubobject_map, a.wt_eq, b.wt_eq]
    exact h.wt_bin.symm

end Keel

variable [HasColimitsOfShape ℝ C] [HasExactColimitsOfShape ℝ C] [SubobjectComplete C]
variable {p : Nat.Primes} {K : Keel C D p}
  {G H B : CochainComplex C ℤ} {U : ∀ i, Slot p (H.X i)}
  {R : Stack D} {r : Reactor R} {a l c t : ℝ}
  {w : Wharf H U (r.image K.rev) a l} {z : ℕ}

section
variable {S : Stack C} {q : Reactor S}
namespace Wharf
variable (w : Wharf H U q a l) (i : ℤ)

omit [HasColimitsOfShape ℕ C]
lemma read_lat : (w.lat l i).Factors (w.read l l i) := by
  rw [← image_le_iff, w.lat_eq le_rfl]
  exact le_sup_right

def shorten : ((U i).U l 0 : C) ⟶ (w.lat l i : C) :=
  factorThru _ _ (w.read_lat i)

@[reassoc] lemma shorten_arrow : w.shorten i ≫ (w.lat l i).arrow = w.read l l i :=
  factorThru_arrow ..

lemma fasting :
    Fastens (w.shorten i) (w.set l i) (w.inlet l i) (w.cross.f i) := by
  have e : w.set l i ≫ w.cross.f i = w.shorten i ≫ w.inlet l i := by
    rw [← cancel_mono (w.store i).arrow, assoc, w.cross_arrow,
      assoc, w.inlet_arrow, w.shorten_arrow_assoc, w.stage w.al]
  constructor
  · exact e
  · intro u v h
    obtain ⟨b, rfl⟩ : ∃ b, ap (w.set l i) b = u := by
      rw [← mem_imageSubobject, ← w.tack le_rfl, mem_pull, h, mem_imageSubobject]
      exact ⟨_, rfl⟩
    rw [← ap_comp, e, ap_comp] at h
    exact ⟨_, rfl, injective_ap _ h⟩
  · intro n
    have k := FM.mem_top n
    rw [← w.tack_top le_rfl i, mem_sup] at k
    simp only [mem_imageSubobject] at k
    obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := k
    exact ⟨_, _, rfl⟩

end Wharf
end

/-- Input data relating an afloat wharf to the vertical target `Y`.
Here the representation via port and residue is taken on `Y`
already realized. -/
structure Junction (h : Afloat w c t z) (g : G ⟶ H) (j : G ⟶ B)
    (Y : CochainComplex C ℤ) where
  patch (i : ℤ) : Patch (U i) (g.f i)
  X : ℤ → D
  P : ℤ → D
  Z : ℤ → D
  hook (i : ℤ) : (patch i).X l ⟶ K.rev.obj (X i)
  arch (i : ℤ) : B.X i ⟶ K.rev.obj (Z i)
  tied (i : ℤ) : K.Tie (hook i)
  arch_tied (i : ℤ) : K.Tie (arch i)
  seg (i : ℤ) : SumFrame (X i) (P i) (Z i)
  sober (i : ℤ) : K.Sober (seg i)
  rep (i : ℤ) :
    SumFrame (K.rev.obj (P i)) (((R.image K.rev).slot l).term i) (Y.X i)
  F (i : ℤ) : X i ⟶ (R.slot l).term i
  q (i : ℤ) : K.rev.obj (Z i) ⟶ Y.X i
  seg_eq (i : ℤ) : hook i ≫ K.rev.map (seg i).inl =
    (patch i).emb l ≫ j.f i ≫ arch i
  read_eq (i : ℤ) : hook i ≫ K.rev.map (F i) = (patch i).loc l ≫ w.read l l i
  inl (i : ℤ) : K.rev.map (seg i).inl ≫ q i = -(K.rev.map (F i) ≫ (rep i).inr)
  inr (i : ℤ) : K.rev.map (seg i).inr ≫ q i = (rep i).inl
  comm (i : ℤ) :
    arch i ≫ q i ≫ Y.d i (i+1) = B.d i (i+1) ≫ arch (i+1) ≫ q (i+1)
  jump (i : ℤ) (hi : i ≠ 0) :
    (R.image K.rev).slide a l i ≫ (rep i).inr ≫ Y.d i (i+1) =
      (r.image K.rev).jump a l i ≫ (rep (i+1)).inr
  reach (i : ℤ) : ∃ v u, 𝟙 _ = v ≫ F i + u ≫ R.slide a l i
  rat (i : ℤ) : Frac.IsLocal (some p.val) (Y.X i)

namespace Junction
variable {h : Afloat w c t z} {g : G ⟶ H} {j : G ⟶ B} {Y : CochainComplex C ℤ}
  (x : Junction h g j Y)

def bmap : B ⟶ Y :=
  ofHom (fun i => x.arch i ≫ x.q i)
    (fun i => by rw [assoc, x.comm])

def inLow (i : ℤ) := (x.patch i).loc l ≫ w.shorten i
def inV (i : ℤ) := (w.lat l i).arrow ≫ (x.rep i).inr
def lat (i : ℤ) := (x.rep i).bin.subobj (K.wt (x.P i)) (w.lat l i)

lemma low (i : ℤ) :
    Loadout ((x.patch i).emb l ≫ j.f i) (x.inLow i) (x.bmap.f i) (x.inV i) (x.lat i) := by
  have es : ((x.sober i).frame (x.tied i) (K.tie_wt _) (x.arch_tied i)).inl =
      (x.patch i).emb l ≫ j.f i := by
    apply (x.arch_tied i).eq
    rw [Keel.Sober.frame_inl, x.seg_eq, assoc]
  rw [← es]
  refine lowLoad _ _ _ (x.rep i) _ (x.arch i ≫ x.q i) ?_ ?_
  · rw [Keel.Sober.frame_inl_assoc, x.inl, Preadditive.comp_neg]
    erw [reassoc_of% x.read_eq, inLow, assoc _ (w.shorten i), w.shorten_arrow_assoc]
  · rw [Keel.Sober.frame_inr_assoc, x.inr]

lemma fastening (i : ℤ) :
    Fastens (x.inLow i) (h.mooring.boarding g l i (x.patch i)) (w.inlet l i)
      ((h.mooring.toM g).f i) :=
  (h.mooring.moors g l i (x.patch i)).paste (w.fasting i)

lemma loaded (i : ℤ) :
    ∃ q : w.stash.X i ⟶ Y.X i, w.inlet l i ≫ q = x.inV i ∧
      Loadout ((h.mooring.iX g j).f i) ((h.mooring.toM g).f i)
        (x.bmap.f i) q (x.lat i) :=
  (x.low i).fill (x.fastening i) _ (h.mooring.boarding_globals_assoc ..)

def residue (i : ℤ) := (x.loaded i).choose

@[reassoc] lemma proj_low (i : ℤ) :
    w.inlet l i ≫ x.residue i = (w.lat l i).arrow ≫ (x.rep i).inr :=
  (x.loaded i).choose_spec.1

@[reassoc] lemma proj_addr (i : ℤ) :
    (h.mooring.toM g).f i ≫ x.residue i = - ((h.mooring.iX g j).f i ≫ x.bmap.f i) :=
  eq_neg_of_add_eq_zero_right ((x.loaded i).choose_spec.2.zero)

def defect (i : ℤ) :=
  x.residue i ≫ Y.d i (i+1) - w.stash.d i (i+1) ≫ x.residue (i+1)

@[reassoc] lemma addr (i : ℤ) :
    (h.mooring.toM g).f i ≫ x.defect i = 0 := by
  rw [defect, Preadditive.comp_sub, x.proj_addr_assoc, sub_eq_zero]
  erw [(h.mooring.toM g).comm_assoc, x.proj_addr]
  rw [Preadditive.neg_comp, Preadditive.comp_neg, assoc, x.bmap.comm]
  rw [(h.mooring.iX g j).comm_assoc]

lemma addr_low (i : ℤ) :
    x.inLow i ≫ w.inlet l i ≫ x.defect i = 0 := by
  rw [← (x.fastening i).comm_assoc, x.addr, comp_zero]

lemma early (i : ℤ) (hi : i ≠ 0)
    {A : C} (u : A ⟶ ((R.image K.rev).slot a).term i)
    (v : A ⟶ (w.lat l i : C))
    (e : u ≫ (R.image K.rev).slide a l i = v ≫ (w.lat l i).arrow) :
    v ≫ w.inlet l i ≫ x.defect i = 0 := by
  let s := u ≫ (r.image K.rev).jump a l i
  have d : s ≫ (R.image K.rev).enter l _ =
      v ≫ w.inlet l i ≫ w.stash.d i (i+1) ≫ (w.store (i+1)).arrow := by
    rw [w.d_arrow, w.inlet_arrow_assoc, ← reassoc_of% e,
      (R.image K.rev).slide_enter_assoc i w.al,
      (r.image K.rev).enter_d i w.base w.gain, ← assoc]
  have hs : (w.lat l (i+1)).Factors s := by
    rw [← image_le_iff, Wharf.lat, ← push_le_iff_le_pull, ← image_comp, d]
    rw [← assoc, ← assoc, image_comp]
    exact (push_le_image ..).trans (by rw [imageSubobject_mono, mk_arrow])
  have t := factorThru_arrow _ _ hs
  have k : factorThru _ _ hs ≫ w.inlet l (i+1) =
      v ≫ w.inlet l i ≫ w.stash.d i (i+1) := by
    rw [← cancel_mono (w.store (i+1)).arrow, assoc, w.inlet_arrow, reassoc_of% t, d, assoc, assoc]
  rw [defect, Preadditive.comp_sub, Preadditive.comp_sub, sub_eq_zero,
    proj_low_assoc, ← reassoc_of% e, x.jump i hi,
    ← reassoc_of% k, x.proj_low, reassoc_of% t, ← assoc]

lemma included (i : ℤ) :
    MapsTo ((R.image K.rev).slide a l i) (slipper w.ref a i) (w.lat l i) := by
  rw [MapsTo, Wharf.lat, ← push_le_iff_le_pull, ← push_comp,
    (R.image K.rev).slide_enter i w.al]
  exact (le_shoal _ w.seed i).trans le_sup_left

open Frac

variable [HasExactColimitsOfShape ℕ C]

lemma low_comm (i : ℤ) (hi : i ≠ 0) :
    w.inlet l i ≫ x.defect i = 0 := by
  have ha := ((Keel.bed_of_close (h.close_slipper le_rfl)).spans hi).hull (K.local_obj _)
  have hl := ((h.bed le_rfl).spans hi).hull (K.local_obj _)
  have hr := x.rat (i+1)
  let k := hl.desc hr (w.inlet l i ≫ x.defect i)
  have ek : (w.lat l i).arrow ≫ k = w.inlet l i ≫ x.defect i := hl.comp_desc ..
  have ka : (R.image K.rev).slide a l i ≫ k = 0 := by
    apply ha.ext hr
    rw [← (included i).restrict_arrow_assoc, ek, comp_zero]
    exact x.early i hi _ _ (included i).restrict_arrow.symm
  have kx : K.rev.map (x.F i) ≫ k = 0 := by
    apply (x.tied i).hull.ext hr
    rw [reassoc_of% x.read_eq, ← w.shorten_arrow_assoc, ek, comp_zero]
    rw [← assoc]
    exact x.addr_low i
  have zero : k = 0 := by
    obtain ⟨_, _, eq⟩ := x.reach i
    have t := congrArg K.rev.map eq
    rw [K.rev.map_id, K.rev.map_add, K.rev.map_comp, K.rev.map_comp, R.map_slide] at t
    erw [← id_comp k, t]
    simp [ka, kx]
  rw [← ek, zero, comp_zero]

lemma residue_comm (i : ℤ) :
    x.residue i ≫ Y.d i (i+1) = w.stash.d i (i+1) ≫ x.residue (i+1) := by
  rw [← sub_eq_zero, ← defect]
  by_cases hi : i = 0
  · subst i
    have e : IsZero (w.store 0 : C) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (w.store 0).arrow, id_comp, zero_comp, h.blank]
      simp
    exact e.eq_of_src ..
  · exact (x.fastening i).ext (by rw [x.low_comm i hi, comp_zero])
      (by rw [x.addr, comp_zero])

@[instance_reducible]
def quay : Quay h.mooring g j Y where
  covers := h.mooring.covers_of_patch g l (w.le_all l) x.patch
  lat := x.lat
  qB := x.bmap
  qM := ofHom x.residue x.residue_comm
  load i := (x.loaded i).choose_spec.2

end Junction
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
