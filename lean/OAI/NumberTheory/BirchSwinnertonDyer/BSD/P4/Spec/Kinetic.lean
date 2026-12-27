module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Sectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rename
import Mathlib.Geometry.Manifold.PartitionOfUnity


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.Ports _root_.CategoryTheory CategoryTheory

open Depth P3.Stars P3.Vol OpenPort

namespace Click

/-! ## Dials and clocks -/

section
variable {P : Probe} [P.Saturated] {X : PropCat (Ban ℂ P)}

lemma time_formula (x : Clock X) (l : ℝ) (hl : x.face = .unit l) :
    HasSum (fun n => (((2 ^ (n+1))⁻¹ : ℂ) • (x.bits.bit n).asHom).mat)
      (x.time - (l : ℂ) • 1).asHom.mat := by
  rw [Clock.time,hl,ClockFace.unit_lo,ClockFace.unit_width,one_smul,
    Complex.coe_smul]
  erw [add_sub_cancel_left]
  refine x.hasSum.congr_fun ?_
  intro n
  rw [show ((2 ^ (n+1))⁻¹ : ℂ) = ((Bit.mesh (n+1):ℝ):ℂ) by simp [Bit.mesh],
    Complex.coe_smul]
  rfl

lemma time_iff (x : Clock X) (l : ℝ) (hl : x.face = .unit l) (τ : End X) :
    (∀ y z,
      HasSum (fun n => ((2 ^ (n+1))⁻¹ : ℂ) • (x.bits.bit n).asHom.mat y z)
        ((τ - (l : ℂ) • 1).asHom.mat y z)) ↔ τ = x.time := by
  let a := Mat.hasSum_iff.mp (time_formula x l hl)
  refine ⟨fun h => ?_, fun e => e ▸ a⟩
  apply (sub_left_inj (a := (l : ℂ) • 1)).mp
  exact MatSystem.hom_ext (Mat.ext fun y z => (h y z).unique (a y z))

end

section
variable {P : Probe} [P.Saturated] {X : PropCat (Ban ℝ P)} (x : Clock X)

local notation "xc" => PropCat.complexify P

def azure : Clock ((xc).obj X) where
  face := x.face
  bits := {
    bit := fun i => (xc).mapEndRingHom X (x.bits.bit i)
    idem := fun i => by rw [← map_mul,x.bits.idem]
    commute := fun i j => (x.bits.commute i j).map _
  }
  tame := by
    obtain ⟨l,h,a,b,d⟩ := x.tame
    exact ⟨l,h,a,b,d.map (PropCat.complexify_preserves P)⟩

lemma azure_time :
    (azure x).time.asHom = (xc).map x.time.asHom := by
  have h : (azure x).bits.dtime.asHom = (xc).map x.bits.dtime.asHom := by
    apply MatSystem.hom_ext
    refine (azure x).hasSum.unique ?_
    refine (x.hasSum.map (Mat.mapAddHom (Ban.complexify P))
      (Mat.continuous_map _ (PropCat.complexify_preserves.{0} P).continuous)).congr_fun ?_
    intro i
    exact congrArg MatSystem.Hom.mat
      ((xc).map_smul (Bit.mesh (i+1)) (x.bits.bit i)).symm
  rw [Clock.time_asHom,Clock.time_asHom,h,
    Functor.map_add,Functor.map_smul,Functor.map_smul,(xc).map_id]
  rfl
end

section
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] {X : PropCat C}
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma tame_iff (b : Bit X) : Clock.Tame b ↔
    ∃ K : ℝ, 0 < K ∧
      Weight (ι := ℕ × X.seq.ι × X.seq.ι)
        (X := fun p => X.seq.obj p.2.1) (Y := fun p => X.seq.obj p.2.2)
        (fun p => ell p.1 + ell (X.seq.d p.2.1) + ell (X.seq.d p.2.2))
        (fun p => Clock.ε * p.1 - max ((X.seq.d p.2.1 : ℝ) - X.seq.d p.2.2) 0 / K)
        (fun p => (b.bit p.1).asHom.mat p.2.2 p.2.1) := by
  constructor
  · rintro ⟨l,_,e,f,d⟩
    obtain ⟨P,h⟩ := d.entries.weight
    refine ⟨l.K,l.pos,P,?_⟩
    rintro ⟨n,x,y⟩
    simpa [Entry.param,abs_of_nonneg (ell_nonneg _),
      Label.phi,Label.s,e (),f (),sub_eq_add_neg] using h ⟨((),n),x,y⟩
  · rintro ⟨K,k,P,h⟩
    refine ⟨.single 0 K k,Clock.ε_lt,fun _ => rfl,fun _ => rfl,
      .const ..,.const ..,.const ..,P,?_⟩
    rintro ⟨⟨_,n⟩,x,y⟩
    simpa [Entry.param,abs_of_nonneg (ell_nonneg _),
      Label.phi,Label.s,sub_eq_add_neg] using h ⟨n,x,y⟩

end

lemma map_cell {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (b : ℕ → R) {n} (i : Fin n → Bool) :
    f (cell b i) = cell (fun j => f (b j)) i := by
  simp [cell,map_list_prod,apply_ite f,List.map_ofFn,Function.comp_def]

section
variable (C : Context)
local notation "st" => EntCat.static (Ban ℂ C.R.P.up)
local notation "hd" => EntCat.head (Ban ℂ C.R.P.up)
variable {X : EntCat (Ban ℂ C.R.P.up)}

lemma estimate_iff (bit : ℕ → End X) (b : Bit ((hd).obj X))
    (e : ∀ n, (hd).map (bit n).asHom = (b.bit n).asHom) :
    BitEstimate (dock C) bit ↔ Clock.Tame b := by
  rw [tame_iff]
  simp only [BitEstimate,weigh_iff,← e]
  rfl

lemma hasSum_iff (l : ℝ) (bit : ℕ → End X) (τ : End X)
    (x : Clock ((hd).obj X)) (h : x.face = .unit l)
    (e : ∀ n, (hd).map (bit n).asHom = (x.bits.bit n).asHom) :
    (∀ y z, HasSum
      (fun n => ((2 ^ (n+1))⁻¹ : ℂ) • (dock C).entry (bit n).asHom y z 0)
      ((dock C).entry (τ - (l : ℂ) • 1).asHom y z 0)) ↔
      (hd).mapEndRingHom _ τ = x.time := by
  rw [← time_iff _ _ h]
  have s : ((hd).mapEndRingHom _ τ - (l : ℂ) • 1).asHom =
      (hd).map (τ - (l : ℂ) • 1).asHom := by
    change _ = (hd).map (τ.asHom - (l : ℂ) • 𝟙 X)
    rw [Functor.map_sub,Functor.map_smul,(hd).map_id]
    rfl
  simp only [s, ← e]
  rfl

lemma dial {A : PropCat (Ban ℂ C.R.P.up)}
    (x : Clock A) (l : ℝ) (h : x.face = .unit l) :
    Dial (dock C) l (fun n => (st).mapEndRingHom A (x.bits.bit n))
      ((st).mapEndRingHom A x.time) where
  static_bit _ := rfl
  static_time := rfl
  idem n := by rw [← map_mul,x.bits.idem]
  commute m n := (x.bits.commute m n).map _
  cost := (estimate_iff C (fun n => (st).mapEndRingHom A (x.bits.bit n)) x.bits
    (fun _ => rfl)).mpr x.tame
  hasSum := (hasSum_iff C l (fun n => (st).mapEndRingHom A (x.bits.bit n))
    ((st).mapEndRingHom A x.time) x h (fun _ => rfl)).mpr rfl

lemma extract {l : ℝ} {bit : ℕ → End X} {τ : End X} (h : Dial (dock C) l bit τ) :
    ∃ x : Clock ((hd).obj X), x.face = .unit l ∧
      (∀ {n} (s : Fin n → Bool), (cell bit s).asHom = (st).map (x.cell s)) ∧
      τ = (st).mapEndRingHom _ x.time := by
  let b : Bit ((hd).obj X) :=
    ⟨_, fun n => ?_,fun m n => (h.commute m n).map ((hd).mapEndRingHom X)⟩
  let x : Clock ((hd).obj X) :=
    ⟨.unit l,b,(estimate_iff C bit b (fun _ => rfl)).mp h.cost⟩
  have t : (fun i => (st).mapEndRingHom _ (x.bits.bit i)) = bit := funext h.static_bit
  refine ⟨x,rfl, fun s => ?_, ?_⟩
  · rw [← t]
    exact (map_cell ((st).mapEndRingHom _) x.bits.bit s).symm
  · rw [← (hasSum_iff C _ bit τ x rfl (fun _ => rfl)).mp h.hasSum]
    exact h.static_time.symm
  rw [← map_mul,h.idem]

lemma box_eq (l : ℝ) {n : ℕ} (s : Fin n → Bool) :
    (ClockFace.unit l).box s = box l s := by
  simp only [ClockFace.box,ClockFace.lower_val,ClockFace.upper_val,ClockFace.unit_lo,
    ClockFace.unit_width,one_mul,← add_assoc]
  rfl

variable {Y Z : EntCat (Ban ℂ C.R.P.up)}
local notation "fg" => EntCat.forget (Ban ℂ C.R.P.up)
local notation "D" => dock C

lemma static_l (f : (hd).obj X ⟶ (hd).obj Y) (g : Y ⟶ Z) (k : ℕ) :
    EntCat.coeff ((st).map f ≫ g) k = f ≫ EntCat.coeff g k := by
  change (fg).map ((st).map f ≫ g) k = _
  rw [(fg).map_comp, EntCat.forget_static]
  exact Formal.const_comp_apply ..

lemma static_r (f : X ⟶ Y) (g : (hd).obj Y ⟶ (hd).obj Z) (k : ℕ) :
    EntCat.coeff (f ≫ (st).map g) k = EntCat.coeff f k ≫ g := by
  change (fg).map (f ≫ (st).map g) k = _
  rw [(fg).map_comp, EntCat.forget_static]
  exact Formal.comp_const_apply ..

lemma dc_ext {f g : X ⟶ Y} (e : ∀ k, (D).coeff f k = (D).coeff g k) : f = g :=
  EntCat.coeff_ext fun n => (st).map_injective (e n)

lemma dc_zero (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) :
    (D).coeff ((D).coeff f 0 ≫ g) k = (D).coeff f 0 ≫ (D).coeff g k :=
  (congrArg (st).map (static_l C _ g k)).trans ((st).map_comp ..)

def turn (x : Clock ((hd).obj X)) : X ⟶ X := (PMCat.entire _).map x.exp

lemma turn_iso (x : Clock ((hd).obj X)) : IsIso (turn C x) :=
  (PMCat.entire _).map_isIso x.exp

lemma track_turn (x : Clock ((hd).obj X)) (y : Clock ((hd).obj Y))
    (v : X ⟶ Y) (h : ∀ n, x.Tracks (EntCat.coeff v n) y) :
    turn C x ≫ v = v ≫ turn C y := by
  apply EntCat.coeff_ext
  intro k
  rw [EntCat.coeff_comp,EntCat.coeff_comp, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m,n⟩ _
  change EntCat.coeff (turn C x) n ≫ EntCat.coeff v m = _
  rw [← static_r C, ← static_l C]
  have e : turn C x ≫ (st).map (EntCat.coeff v m) =
      (st).map (EntCat.coeff v m) ≫ turn C y := by
    have := congrArg (PMCat.entire _).map (h m).exp
    rw [Functor.map_comp,Functor.map_comp] at this
    exact this
  rw [e]

lemma wave {T : Type*} [Category* T] [Preadditive T] [Linear ℝ T]
    (F : T ⥤ EntCat (Ban ℂ C.R.P.up)) [F.Additive] [F.Linear ℝ] {U : T}
    (t : End U) (k : ℕ) :
    F.map (Formal.Exp t k) =
      ((-1)^k / k.factorial : ℂ) • ((F.mapEndRingHom _ t)^k).asHom := by
  rw [show ((-1)^k / k.factorial : ℂ) = (((-1)^k / k.factorial : ℝ) : ℂ) by simp,
    Complex.coe_smul, ← map_pow]
  exact F.map_smul _ _

lemma turn_coeff (x : Clock ((hd).obj X)) (k : ℕ) :
    (D).coeff (turn C x) k =
      ((-1)^k / k.factorial : ℂ) • (((st).mapEndRingHom _ x.time)^k).asHom := by
  exact wave C (st) x.time k

lemma read_spin {F : Test ⥤ (D).Obj} {a b} {h : a ≤ b} {l bit τ}
    (g : Spins (D) F h l bit τ) :
    ∃ x : Clock ((hd).obj (F.obj b)), x.face = .unit l ∧
      (∀ {n} (s : Fin n → Bool), (cell bit s).asHom = (st).map (x.cell s)) ∧
      F.map (homOfLE h) = (D).coeff (F.map (homOfLE h)) 0 ≫ turn C x := by
  obtain ⟨x,xl,xb,rfl⟩ := extract C g.toDial
  refine ⟨x,xl,xb,dc_ext C fun k => ?_⟩
  rw [dc_zero, turn_coeff]
  exact g.coeff k

end

/-! ## Rigidity -/

open scoped ContDiff Manifold

private lemma shave (b : Test) (i : ℕ) {S T : Set ℝ}
    (hS : IsClosed S) (hT : IsClosed T) (d : Disjoint S T) :
    ∃ c : Test, b ≤ c ∧
      b.Shaves c i ∧
      (∀ x ∈ S, c.wind i x = 0) ∧ ∀ x ∈ T, c.wind i x = b.wind i x := by
  obtain ⟨f,p,q,u,v⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    (n := ⊤) 𝓘(ℝ,ℝ) hS hT d
  let w j := if j = i then b.wind j * f else b.wind j
  have s (j x) : w j x ∈ Set.Icc 0 (b.wind j x) := by
    unfold w
    split
    · have fx := q (Set.mem_range_self x)
      exact ⟨mul_nonneg (b.nonneg _ _) fx.1,
        mul_le_of_le_one_right (b.nonneg _ _) fx.2⟩
    · exact ⟨b.nonneg _ _,le_rfl⟩
  let c : Test :=
    { b with
      wind := w
      nonneg := fun _ _ => (s ..).1
      smooth := fun j => by
        unfold w
        split
        · exact (b.smooth j).mul (contMDiff_iff_contDiff.mp p)
        · exact b.smooth j
      compact := fun j => by unfold w; split; exact (b.compact j).mul_right; exact b.compact j
      short := fun j h g => by
        obtain ⟨l,k,t,r⟩ := b.short j h g
        exact ⟨l,k,t,fun x hx => r x (hx.trans_le (s ..).2)⟩ }
  refine ⟨c,⟨le_rfl,?_⟩,⟨rfl,rfl,fun x => (s ..).2,fun _ h => ite_eq_right h⟩,?_,?_⟩
  · intro t d h
    exact ⟨h.1, fun j l => (h.2 j l).trans_le (s ..).2⟩
  · intro x hx; simp [c, w, (u x).mp hx]
  · intro x hx; simp [c, w, (v x).mp hx]

variable {P : BSDSpec.Laurent.Plaza} {L : BSDSpec.Laurent.Alphabet P}
variable {B : Board L ℂ} (D : Dock B)

lemma disjoint_cells {F G : Test ⥤ D.Obj} (fh : Kinetic D F) (gh : Kinetic D G)
    {a b} (h : a ≤ b) {l k bit bit' τ τ'} (p : Spins D F h l bit τ) (q : Spins D G h k bit' τ')
    (v : F.obj b ⟶ G.obj b)
    (hv : ∀ {c} (g : b ⟶ c), b.Shaves c a.root → ∃ w, F.map g ≫ w = v ≫ G.map g)
    {m n} (i : Fin m → Bool) (j : Fin n → Bool) (d : Disjoint (box l i) (box k j)) :
    (cell bit i).asHom ≫ v ≫ (cell bit' j).asHom = 0 := by
  obtain ⟨c,g,s,e₁,e₂⟩ := shave b a.root
    (by unfold box; exact isClosed_Icc)
    (by unfold box; exact isClosed_Icc) d
  obtain ⟨w,hw⟩ := hv (homOfLE g) s
  obtain ⟨u,z⟩ := q.through j g s e₂
  rw [← z,gh.fixed g s.2.1, ← Category.assoc v, ← hw,
    Category.assoc, ← Category.assoc, ← fh.fixed g s.2.1,
    p.kills i g s e₁, Limits.zero_comp]

lemma unique (t : Kinetic.Intertwining D) : Kinetic.Uniqueness D := by
  intro F G fh gh e c
  refine CategoryTheory.Functor.ext (congrFun e) ?_
  intro a b f
  have z := (t F G fh gh f (eqToHom (congrFun e a)) (eqToHom (congrFun e b))
    (fun g s => ⟨eqToHom (congrFun e _),by
      rw [show g = homOfLE (leOfHom g) from Subsingleton.elim ..,
        ← fh.fixed _ s.2.1, ← gh.fixed _ s.2.1]
      exact c _⟩)).mpr (c f)
  rw [← Category.assoc, ← z, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Click

open Click

public theorem kinetic_intertwining (C : Context) : Kinetic.Intertwining (dock C) := by
  intro F G fh gh a b f u v hv
  have h := leOfHom f
  rw [show f = homOfLE h from Subsingleton.elim ..]
  by_cases e : a.root = b.root
  · rw [fh.fixed h e,gh.fixed h e]
  obtain ⟨l,_,_,p⟩ := fh.moves h e
  obtain ⟨k,_,_,q⟩ := gh.moves h e
  obtain ⟨x,xl,xc,xf⟩ := read_spin C p
  obtain ⟨y,yk,yc,yf⟩ := read_spin C q
  have z := track_turn C x y v (by
    intro n m o i j ne
    rw [xl,yk,box_eq,box_eq]
    by_contra r
    apply ne
    rw [← static_r C, ← static_l C, ← xc, ← yc,
      disjoint_cells _ fh gh h p q v hv i j
        (Set.disjoint_left.mpr fun t s u => r ⟨t,s,u⟩)]
    rfl)
  have := turn_iso C y
  conv_lhs => rw [xf, yf, Category.assoc, z, ← Category.assoc,
    ← Category.assoc, cancel_mono]

public theorem kinetic_uniqueness (C : Context) : Kinetic.Uniqueness (dock C) :=
  Click.unique _ (kinetic_intertwining C)

namespace Click

/-! ## Sector supplement implies kinetic -/

variable {a b : Test} {i : ℕ} {l : ℝ}

lemma sector {s} : a.Sector s ↔ IsSector a.face s := by
  constructor
  · intro h
    induction h with
    | wall l x y => exact .le x y l
    | empty => exact .empty
    | inter _ _ x y => exact x.inter y
    | compl _ x => exact x.compl
  · intro h
    induction h with
    | le x y l => exact .wall l x y
    | empty => exact .empty
    | inter _ _ x y => exact x.inter y
    | compl _ x => exact x.compl

lemma shrink (h : a.Shrinks b) : Slice.Test.Shrink (rock a) (rock b) :=
  ⟨⟨h.1.le,h.2.1,fun _ => h.2.2 _⟩,h.1⟩

lemma shave_shrinks (h : a.Shaves b i) : a.Shrinks b := by
  refine ⟨h.1,h.2.1,fun j _ => ?_⟩
  by_cases e : j = i
  · exact e ▸ h.2.2.1
  · exact (h.2.2.2 j e).le

/-- A frame for a leaf. -/
structure Framed (a : Test) (i : ℕ) (l : ℝ) : Prop where
  leaf : a.Leaf i
  fits : ∀ t ∈ a.times, t i - t a.root ∈ Set.Ico l (l+1)

lemma held (leaf : a.Leaf i) :
    ∃ l, (∀ t, 0 < a.wind i t → t ∈ Set.Ico l (l+1)) ∧ Framed a i l := by
  obtain ⟨l,k,h,g⟩ := a.short i leaf.1 leaf.2
  have w (t) (ht : 0 < a.wind i t) : t ∈ Set.Ico l (l+1) :=
    ⟨(g t ht).1, ((g t ht).2.trans_lt (by linarith))⟩
  exact ⟨l,w,leaf,fun t ht => w _ (ht _ leaf)⟩

def Framed.socket (h : Framed a i l) : Slice.Test.Socket (rock a) where
  j := i
  mem := h.leaf.1
  frame := .unit l
  fits := by rw [ClockFace.frame,ClockFace.unit_hi]; exact h.fits
  lo hj := (h.leaf.2 hj).elim

lemma Framed.stripe (h : Framed a i l) (n : ℕ) :
    a.stripe i l n = h.socket.stripe n := by
  ext t
  change (_ ∧ _) ↔
    (t i - t a.root ∈ (ClockFace.unit l).frame ∧
      (ClockFace.unit l).digit n (t i - t a.root) = true)
  simp [ClockFace.frame, ClockFace.digit_eq_true, ClockFace.step, mul_comm]

section
variable {C : Context} {I : Type*} [Category* I]
variable {F : I ⥤ Test ⥤ (dock C).Obj} (S : Sectors (dock C) F) (X : I)
local notation "D" => dock C

lemma wide {s} (hs : a.Sector s) (h : a.times ⊆ s) :
    S.cut X a s = 1 := by
  have z := S.support X hs.compl (Set.disjoint_left.mpr fun _ e u => e (h u))
  rwa [S.compl X hs,sub_eq_zero, eq_comm] at z

lemma localize (h : Framed a i l) {n} (u : Fin n → Bool) :
    ∃ s, a.Sector s ∧
      cell (fun j => S.cut X a (a.stripe i l j)) u = S.cut X a s ∧
      ∀ t ∈ s, t i - t a.root ∈ box l u := by
  let r := h.socket
  let δ (t : ℕ → ℝ) := t i - t a.root
  let bit j := S.cut X a (r.stripe j)
  let f (j : Fin n) := if u j then bit j else 1 - bit j
  have aux (v : List (Fin n)) :
      ∃ s, a.Sector s ∧ (v.map f).prod = S.cut X a s ∧
        ∀ t ∈ s, δ t ∈ r.frame.frame ∧ ∀ j ∈ v, r.frame.digit j (δ t) = u j := by
    induction v with
    | nil =>
      have b : a.Sector {t | δ t ∈ r.frame.frame} :=
        sector.mpr (.Ico h.leaf.1 a.root_mem _ _)
      exact ⟨_,b,(wide S X b (fun _ => r.fits _)).symm,by simp⟩
    | cons j v ih =>
      obtain ⟨s,hs,e,g⟩ := ih
      have b := sector.mpr (r.stripe_sector j)
      rw [List.map_cons, List.prod_cons, e]
      unfold f
      split
      · rename_i hj
        refine ⟨_,b.inter hs,(S.inter X b hs).symm,fun t ht => ?_⟩
        rw [List.forall_mem_cons,hj]
        exact ⟨ht.1.1,ht.1.2,(g t ht.2).2⟩
      · rename_i hj
        unfold bit
        rw [← S.compl X b]
        refine ⟨_,b.compl.inter hs,(S.inter X b.compl hs).symm,fun t ht => ?_⟩
        obtain ⟨k,m⟩ := g t ht.2
        have p : r.frame.digit j (δ t) ≠ true := fun z => ht.1 ⟨k,z⟩
        rw [List.forall_mem_cons]
        exact ⟨k,Bool.eq_iff_iff.mpr (iff_of_false p hj),m⟩
  obtain ⟨s,hs,e,g⟩ := aux (List.ofFn id)
  refine ⟨_,hs,?_,fun t ht => ?_⟩
  · simp only [h.stripe]
    rw [List.map_ofFn] at e
    exact e
  · rw [← box_eq]
    obtain ⟨k,m⟩ := g t ht
    exact r.frame.cell_box _ (r.frame.mem_cell.mpr ⟨k,fun j => m j (by simp)⟩)

lemma center (a : Test) : (S.E X a a.root).asHom = 𝟙 _ := by
  refine Eq.trans (b := turn C (.const _ 0)) ?_ ?_
  · apply dc_ext C
    intro k
    rw [(S.exp X a.root_mem).2, turn_coeff, S.zero, Clock.time_const, zero_smul, map_zero]
  · rw [turn,Clock.exp_const_zero,(PMCat.entire _).map_id]

lemma shift (h : a ≤ b) :
    (F.obj X).map (homOfLE h) =
      (D).coeff ((F.obj X).map (homOfLE h)) 0 ≫ (S.E X b a.root).asHom := by
  rw [← S.shift X _ a.root_mem, center, Category.id_comp]

include S

lemma fixed (h : a ≤ b) (e : a.root = b.root) :
    (D).coeff ((F.obj X).map (homOfLE h)) 0 = (F.obj X).map (homOfLE h) := by
  conv_rhs => rw [shift S X h, e, center, Category.comp_id]

/-- The sector supplement implies the kinetic prescription. -/
lemma kinetic_of_sectors : Kinetic D (F.obj X) where
  fixed := fixed S X
  moves {a b} h e := by
    have leaf : b.Leaf a.root := ⟨h.1 a.root_mem,e⟩
    obtain ⟨l,w,k⟩ := held leaf
    refine ⟨_,_,_,S.dial X _ leaf k.fits, w, ?_, ?_, ?_⟩
    · intro n u c g sh hu
      obtain ⟨s,hs,z,q⟩ := localize S X k u
      rw [z, fixed S X g sh.2.1]
      obtain ⟨r,o,-⟩ := S.clip X (homOfLE g) (shave_shrinks sh) hs (by
        intro t ht j _
        by_cases hj : j = a.root
        · subst j; exact (hu _ (q t ht)).symm
        · rw [sh.2.2.2 j hj])
      exact ⟨r,o⟩
    · intro n u c g sh hu
      obtain ⟨s,hs,z,q⟩ := localize S X k u
      have d : S.cut X c s = 0 := by
        refine S.support X (sector.mpr ((sector.mp hs).mono g.1))
          (Set.disjoint_left.mpr fun t ht p => ?_)
        have lt := p a.root ((shrink (shave_shrinks sh)).leaf leaf)
        rw [← sh.2.1, hu _ (q t ht)] at lt
        exact lt_irrefl _ lt
      rw [z, fixed S X g sh.2.1, S.move X _ hs, d]
      exact Limits.comp_zero
    · intro n
      conv_lhs => rw [shift S X h, dc_zero, (S.exp X leaf.1).2]

end

/-! ## Existence on the short star system -/

variable (B : Basin)
local notation "R" => B.route (ℓ := 1/2) le_rfl

def push (s : Slice.Test.Socket (rock a)) : Slice.Test.Socket ((route B).obj a) where
  j := B.axis s.j
  mem := Finset.mem_map_of_mem _ s.mem
  frame := s.frame
  fits := by
    intro t ht
    change t ∈ Slice.Test.times (Slice.Test.rename (rock a) R) at ht
    rw [Slice.Test.times_rename] at ht
    exact s.fits (t ∘ B.axis) ht
  lo e := s.lo (B.axis.injective e)

lemma socket (a : Test) (i : ℕ) :
    ∃ x : Slice.Test.Socket (rock a), i ∈ a.face → x.j = i := by
  by_cases h : a.Leaf i
  · obtain ⟨_,_,k⟩ := held h
    exact ⟨k.socket,fun _ => rfl⟩
  · refine ⟨⟨_,a.root_mem,.unit 0,?_,fun _ => rfl⟩,?_⟩
    · intro t _
      rw [show a.root = Slice.Test.center (rock a) from rfl, sub_self]
      exact (ClockFace.unit 0).lo_mem
    · intro hi
      by_contra n
      exact h ⟨hi,Ne.symm n⟩

def select (a : Test) (i : ℕ) := push B (socket a i).choose

lemma select_j (hi : i ∈ a.face) : (select B a i).j = B.axis i :=
  congrArg _ ((socket a i).choose_spec hi)

variable {J : Type*} [Category* J] {M : Type} {W : M → Window}
variable (G : J ⥤ Pond (B.stars.Short (1/2)) W (StaticCat B.R))
variable (L : ∀ X, (G.obj X).KeepsTime) (X : J)

open Functor in
def flow :=
  asStars (Pond.twistFunctor G L) (fun X => (L X).twist_laws) ⋙
  (whiskeringLeft ..).obj (route B) ⋙ (whiskeringRight ..).obj (thaw B)

local notation "D" => dock B.toContext
local notation "F" => flow B G L

def ribbon :=
  (((L X).twist.toSlice).rename R).map (thaw B)

lemma laws : (ribbon B G L X).Laws :=
  ((L X).twist_laws.toLaws.rename R).map (thaw B)

def time (a : Test) (i : ℕ) : End (((F).obj X).obj a) :=
  (cold B).map ((L X).clock (select B a i)).time.asHom

def E (a : Test) (i : ℕ) : End (((F).obj X).obj a) :=
  (thaw B).map ((L X).clock (select B a i)).exp

def cut (a : Test) (s : Set (ℕ → ℝ)) : End (((F).obj X).obj a) :=
  (ribbon B G L X).cut (rock a) s

lemma cut_static (s : Set (ℕ → ℝ)) :
    (cut B G L X a s).asHom =
      (cold B).map ((G.obj X).cut ((route B).obj a) (renameSector B.axis s)) :=
  thaw_mist B _

lemma dial_live (h : Framed a i l) :
    Dial (D) l (fun n => cut B G L X a (a.stripe i l n)) (time B G L X a i) := by
  let s := push B h.socket
  let x := (L X).clock s
  let y := azure x
  let r := (EntCat.static _).mapEndRingHom ((PropCat.complexify _).obj
    ((G.obj X).obj ((route B).obj a)))
  have w : time B G L X a i = r y.time := by
    change (cold B).map _ = (EntCat.static _).map (azure x).time.asHom
    rw [(L X).time_congr (select B a i) s (select_j B h.leaf.1), azure_time]
    rfl
  have b (n) : cut B G L X a (a.stripe i l n) = r (y.bits.bit n) := by
    rw [h.stripe]
    exact cut_static B G L X _
  rw [w,funext b]
  exact dial _ y l rfl

lemma water {U V W Z : WetCat B.R}
    {f : U ⟶ V} {g : V ⟶ Z} {p : U ⟶ W} {q : W ⟶ Z}
    (e : f ≫ g = p ≫ q) :
    (thaw B).map f ≫ (thaw B).map g = (thaw B).map p ≫ (thaw B).map q := by
  rw [← Functor.map_comp,← Functor.map_comp,e]

lemma shift_live (f : a ⟶ b) (hi : i ∈ a.face) :
    (E B G L X a i).asHom ≫ ((F).obj X).map f =
      (D).coeff (((F).obj X).map f) 0 ≫ (E B G L X b i).asHom := by
  have h := leOfHom f
  have g := leOfHom ((route B).map f)
  have w : (D).coeff (((F).obj X).map f) 0 =
      (thaw B).map ((mist B.R).map ((G.obj X).arr g)) := by
    rw [thaw_mist]
    exact congrArg (cold B).map ((L X).head_step (.arr g))
  rw [w]
  exact water B (((L X).carries (select B a i) g (select B b i)
      (Pond.Step.arr g).socket
      ((select_j B (h.1 hi)).trans (select_j B hi).symm) rfl).exp_zero ((L X).sync _ _))

def live (sp : ∀ X, (G.obj X).toSlice.Split) : Sectors D F where
  cut := cut B G L
  constant X _ _ _ := by
    rw [cut_static]
    rfl
  inter X {a s t} h g := by
    rw [Set.inter_comm]
    exact (laws B G L X).cut_inter (a := rock a) (sector.mp g) (sector.mp h)
  compl X {a} _ h := (laws B G L X).cut_compl (a := rock a) (sector.mp h)
  support X {a} _ h d := (laws B G L X).support (a := rock a) (sector.mp h) d
  move X _ _ _ f h := ((laws B G L X).arr_cut (rock.monotone (leOfHom f)) (sector.mp h)).symm
  natural _ _ f {a} _ h :=
    let p := Pond.Hom.slice ((Pond.twistFunctor G L).map f)
    let q := Slice.Hom.map (thaw B) (p.rename R)
    q.cut (a := rock a) (sector.mp h)
  split X _ _ _ h := (((L X).twist_split (sp X)).rename R).map (thaw B) (shrink h)
  clip X _ _ _ _ h g k :=
    let t : Slice.Test.Clip _ _ _ :=
      ⟨shrink h,sector.mp g,fun _ u _ v => (k _ u _ v).symm⟩
    ⟨_,(laws B G L X).arr_inv t,(laws B G L X).inv_arr t⟩
  τ := time B G L
  zero X a := by
    have z := (L X).time_center (select B a a.root) (select_j B a.root_mem)
    rw [time,z]
    exact (cold B).map_zero _ _
  dial X _ _ _ h k := dial_live B G L X ⟨h,k⟩
  E := E B G L
  exp X {a i} _ := by
    let x := (L X).clock (select B a i)
    let : (cold B).Linear ℝ := by unfold cold; infer_instance
    exact ⟨(thaw B).map_isIso x.exp, wave B.toContext (cold B) x.time⟩
  shift X _ _ _ f := shift_live B G L X f
  commute X {a i j} _ _ :=
    water B ((L X).sync (select B a j) (select B a i)).exp
  commute_cut X {a i} _ _ h :=
    water B ((L X).exp_cut (select B a i) ((sector.mp h).rename B.axis)).symm
  natural_exp {X Y} f {a i} _ :=
    let s := select B a i
    let p := Pond.Hom.slice (G.map f)
    water B (((L X).clock s).exp_square ((L Y).clock s) rfl
      (fun n => p.cut (s.stripe_sector n)))

end Click

public theorem sectors (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    Nonempty (Sectors (dock B.toContext) (system B S hs)) :=
  let c := inlet B S hs
  ⟨Click.live B c.pondYs c.keepY c.pondY_split⟩

public theorem kinetic (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S) :
    Kinetic (dock B.toContext) ((system B S hs).obj Y) :=
  kinetic_of_sectors (sectors B S hs).some Y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
