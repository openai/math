module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Volume
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Recovery operator summed over a product dissection, one step:
passing its shadow tests suffices for recovery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


section

/-- Several outputs, each freely producible in isolation. -/
def FreeOutputs {X : C} {Y : I → C} (p : ∀ i, X ⟶ Y i) : Prop :=
  ∀ i, ∃ (Z : C) (u : Z ⟶ X), Epi (u ≫ p i) ∧ ∀ j, i ≠ j → u ≫ p j = 0

namespace FreeOutputs

variable {J : Type} [Fintype J] {X : C} {Y : J → C} {p : ∀ j, X ⟶ Y j} (h : FreeOutputs p)
include h

theorem epi : Epi (biproduct.lift p) := by
  constructor
  intro W f g e
  apply biproduct.hom_ext'
  intro i
  obtain ⟨Z,u,ep,r⟩ := h i
  have t : (u ≫ p i) ≫ biproduct.ι Y i = u ≫ biproduct.lift p := by
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc,biproduct.lift_π]
    by_cases k : i = j
    · subst j; rw [biproduct.ι_π_self,Category.comp_id]
    · rw [biproduct.ι_π_ne _ k,comp_zero,comp_zero,r _ k]
  rw [← cancel_epi (u ≫ p i)]
  simp only [Category.assoc,reassoc_of% t,e]

variable [Length C]

theorem codim {U : Subobject X} (le : ∀ j, U ≤ kernelSubobject (p j)) :
    (∑ j, len (Y j)) ≤ len X - size U := by
  have := h.epi
  rw [← size_kernel_add_rk (biproduct.lift p),rk_of_epi,len_biproduct,le_sub_iff_add_le']
  apply add_le_add_left
  refine size_mono (le_kernel_iff.mpr (biproduct.hom_ext _ _ fun j => ?_))
  rw [zero_comp,Category.assoc,biproduct.lift_π,le_kernel_iff.mp (le j)]

theorem ext {U : C} (e : (∑ j, len (Y j)) = len X)
    {f g : U ⟶ X} (w : ∀ j, f ≫ p j = g ≫ p j) : f = g := by
  have := h.epi
  have : Mono (biproduct.lift p) :=
    (rk_eq_len_source_iff _).mp (by rw [rk_of_epi,len_biproduct,e])
  rw [← cancel_mono (biproduct.lift p)]
  exact biproduct.hom_ext _ _ fun j => by
    rw [Category.assoc,Category.assoc,biproduct.lift_π,w]

end FreeOutputs
end

theorem image_le_factor {X Y Z : C} {f : X ⟶ Y} (g : Z ⟶ Y) [Mono g]
    (h : imageSubobject f ≤ imageSubobject g) : ∃ v, f = v ≫ g := by
  have w : f ≫ cokernel.π g = 0 :=
    image_le_kernel_iff.mp (h.trans (image_le_kernel_iff.mpr (cokernel.condition _)))
  exact ⟨_,(Abelian.monoLift_comp _ _ w).symm⟩

variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Mass P ℝ] [Flexible P] [Fine P] {o : I → ℝ} {F : Net (I → Arc P) C}
  {B a b d : I → P} {p q : P} {i j : I}

namespace ArcLaw

variable (k : ArcLaw o F)
include k

/-- Reading at least q on j forces vanishing at p on i,
on the image of sections passing that test. -/
theorem force (ij : i ≠ j) {y} (l : sections B ≤ y) (e : y i = sec (B i))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (r : (Port.down (B j) hq).slot ≤ y j) :
    push (F.go l) (query (secsNet F) B i j hp hq) ≤
      input F y i ((secLE (sub_le_self _ hp)).trans e.ge) := by
  rw [k.input_eval e (sub_le_self _ hp),output,push_le_iff_le_pull,pull_go,
      ← k.joint_down ij B hp hq]
  refine kernel_go_le F (put_le_of (put_le i l le_rfl) ?_)
  rwa [put_ne _ _ _ ij.symm]

theorem le_sum {J : Type*} [Finite J] {y : I → Arc P} {x} (e : y i = sec x)
    {h : J → P} (hn : ∀ j, 0 ≤ h j) (off : Pairwise fun j j' => Off (h j) (h j'))
    {X : Subobject (F.obj y)}
    (le : ∀ j, X ≤ input F y i ((secLE (sub_le_self _ (hn j))).trans e.ge)) :
    X ≤ input F y i ((secLE (sub_le_self _ (finsum_nonneg hn))).trans e.ge) := by
  cases nonempty_fintype J
  suffices ∃ g : sec (x - ∑ᶠ j, h j) ≤ y i, X ≤ input F y i g from this.choose_spec
  rw [finsum_eq_sum_of_fintype]
  refine ⟨_,sum_of_off hn off
    (fun hv => X ≤ input F y i ((secLE (sub_le_self _ hv)).trans e.ge))
    ?_ (fun hp hq a b => (le_inf a b).trans (k.input_inf e (sub_sup ..).symm
      (sub_le_self _ hp) (sub_le_self _ hq)).le) le _⟩
  exact le_top.trans (input_top (by rw [e,sub_zero])).ge

end ArcLaw

/-- Spectators. -/
abbrev Others (i : I) := {j // j ≠ i}

variable [Finite I] {U : Subobject (F.obj (sections B))}
  {ha : 0 ≤ a} {hb : 0 ≤ b}

def shadowTotal {i : I} (h : Others i → P) : P := ∑ᶠ j, h j

theorem ArcLaw.handoff_eq (k : ArcLaw o F) {hd : 0 ≤ d} (db : d ≤ b)
    {h : Others i → P} {f : F.obj (reading B ha) ⟶ F.obj (reading B hb)}
    (r : Handoff F B i ha hb hd (shadowTotal h) f)
    (hn : ∀ j, 0 ≤ h j) (off : Pairwise fun j j' => Off (h j) (h j'))
    (le : ∀ j, U ≤ query (secsNet F) B i j.val (hn j) (hd j)) :
    U.arrow ≫ F.go (readLE B ha) ≫ f ≫ F.go (shareLE B hd db) =
      U.arrow ≫ F.go (readLE B hd) := by
  let z := reading B hd
  let y := put i z (sec (B i))
  have m : sections B ≤ y := le_put_of (readLE B hd) le_rfl
  have e : y i = sec (B i) := put_self ..
  have x := lp i z (sec (B i - shadowTotal h))
  have t := lp i z (sec (B i))
  have g : B i - shadowTotal h ≤ B i := sub_le_self _ (finsum_nonneg hn)
  have := k.sec_split g x t
  refine Relay.transports r _ _ m (x.le t (secLE g))
    (put_mono i z (evalLE _)) (put_le_self (evalLE _)) _ (image_le_factor _ ?_)
  rw [← input_eq (t.turn x)]
  change push (F.go m) U ≤ _
  refine k.le_sum e hn off fun j => (push_mono _ (le j)).trans
    (k.force j.2.symm m e (hn j) (hd j) ?_)
  rw [show y j = z j from put_ne _ _ _ j.property]
  exact le_rfl

variable {J : Type} [Finite J]

def bulk (a : I → P) : ℝ := ∏ᶠ i, mass (a i)

/-- Dissection into a total family of orthogonal shares. -/
structure Dissection (b : I → P) (d : J → I → P) : Prop where
  part : ∀ j, Part (d j) b
  ortho : Pairwise fun j l => ∃ i, d j i + d l i ≤ b i
  total : (∑ᶠ j, bulk (d j)) = bulk b

variable {d : J → I → P}

namespace ArcLaw

variable (k : ArcLaw o F)
include k

omit k [Fine P] [Finite I] in
theorem free_share [Fine P] {o : I → ℝ} {F : Net (I → Arc P) C}
    {b : I → P} [Finite I] {J : Type} [Finite J] {d : J → I → P} (k : ArcLaw o F)
    (w : Dissection b d) (B) (hb : 0 ≤ b) :
    FreeOutputs (X := F.obj (reading B hb))
      (fun j => F.go (shareLE B (w.part j).nonneg (w.part j).le)) := by
  intro j
  refine ⟨_,F.go (inletLE B (w.part j).nonneg (w.part j).le),?_,fun l g => ?_⟩
  · rw [F.go_go]
    have := k.pass (w.part j) B
    exact inferInstanceAs (Epi (F.go ((w.part j).pass B)))
  · rw [F.go_go]
    exact k.inlet_zero _ _ _ _ (w.ortho g) _

variable [Length C]

omit k [Fine P] [Finite I] [Length C] in
theorem reading_len [Fine P] {o : I → ℝ} {F : Net (I → Arc P) C}
    {a : I → P} [Finite I] (k : ArcLaw o F) [Length C]
    {c : ℝ} (m : VolumeLaw o c (secsNet F)) (B) (ha : 0 ≤ a) :
    len (F.obj (reading B ha)) = c * bulk a := by
  simp only [k.length m,bulk,span_reading]

theorem share_ext (w : Dissection b d)
    {X : C} {f g : X ⟶ F.obj (reading B hb)}
    (e : ∀ j, f ≫ F.go (shareLE B (w.part j).nonneg (w.part j).le) =
      g ≫ F.go (shareLE B (w.part j).nonneg (w.part j).le)) :
    f = g := by
  cases nonempty_fintype J
  refine (k.free_share w B hb).ext ?_ e
  obtain ⟨c,m⟩ := k.secs.length
  simp only [k.reading_len m]
  rw [← Finset.mul_sum,← finsum_eq_sum_of_fintype,w.total]

end ArcLaw

/-- Transport along an arrow. -/
def Delivers (F : Net (I → Arc P) C) (B : I → P) (U : Subobject (F.obj (sections B)))
    {x y} (p : sections B ≤ x) (q : sections B ≤ y) (f : F.obj x ⟶ F.obj y) : Prop :=
  U.arrow ≫ F.go p ≫ f = U.arrow ≫ F.go q

namespace Delivers

theorem id {C : Type*} [Category* C] {I : Type*} [Abelian C]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Flexible P] [Fine P]
    {F : Net (I → Arc P) C} {B : I → P} [Finite I] {U : Subobject (F.obj (sections B))}
    {x : I → Arc P} (p : sections B ≤ x) : Delivers F B U p p (𝟙 _) := by simp [Delivers]

theorem comp {C : Type*} [Category* C] {I : Type*} [Abelian C]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Flexible P] [Fine P]
    {F : Net (I → Arc P) C} {B : I → P} [Finite I] {U : Subobject (F.obj (sections B))}
    {x y z : I → Arc P} {p : sections B ≤ x} {q : sections B ≤ y} {r : sections B ≤ z}
    {f : F.obj x ⟶ F.obj y} {g : F.obj y ⟶ F.obj z}
    (hf : Delivers F B U p q f) (hg : Delivers F B U q r g) :
    Delivers F B U p r (f ≫ g) := by
  unfold Delivers at *
  rw [reassoc_of% hf, hg]

theorem of_inverse {C : Type*} [Category* C] {I : Type*} [Abelian C]
    {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Flexible P] [Fine P]
    {F : Net (I → Arc P) C} {B : I → P} [Finite I] {U : Subobject (F.obj (sections B))}
    {x : I → Arc P} {p : sections B ≤ x}
    {g : F.obj x ⟶ F.obj (sections B)}
    (h : F.go p ≫ g = 𝟙 _) : Delivers F B U p le_rfl g := by simp [Delivers,h]

end Delivers

variable [Length C]

theorem ArcLaw.handoff_sum (k : ArcLaw o F) (w : Dissection b d)
    {h : J → Others i → P} {f : J → (F.obj (reading B ha) ⟶ F.obj (reading B hb))}
    (hn : ∀ t j, 0 ≤ h t j)
    (off : ∀ t, Pairwise fun j j' => Off (h t j) (h t j'))
    (le : ∀ t j, U ≤ query (secsNet F) B i j.val (hn t j) ((w.part t).nonneg j))
    (r : ∀ t, Handoff F B i ha hb (w.part t).nonneg (shadowTotal (h t)) (f t)) :
    Delivers F B U (readLE B ha) (readLE B hb) (∑ᶠ t, f t) := by
  cases nonempty_fintype J
  apply k.share_ext w
  intro t
  simp only [Category.assoc,F.go_go,finsum_eq_sum_of_fintype, Preadditive.sum_comp]
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (fun s _ g =>
    Relay.zero (r s) _ (k.inlet_zero _ _ _ _ (w.ortho g)))]
  exact k.handoff_eq (w.part t).le (r t) (hn t) (off t) (le t)

section

variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
variable {f : J → G} {s : G}

/-- One-variable decomposition. -/
structure PartitionOf (s : G) (f : J → G) : Prop where
  nonneg : ∀ j, 0 ≤ f j
  off : Pairwise fun j l => Off (f j) (f l)
  total : (∑ᶠ j, f j) = s

namespace PartitionOf

theorem part (h : PartitionOf s f) (j) : Part (f j) s := by
  classical
  cases nonempty_fintype J
  rw [← h.total,finsum_eq_sum_of_fintype,Part,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j),add_sub_cancel_right]
  exact Off.sum_right (h.nonneg j) (fun l w => h.off (Finset.mem_erase.mp w).1.symm)

theorem le (h : PartitionOf s f) (j) : f j ≤ s := (h.part j).le

theorem add_le (h : PartitionOf s f) {j l} (g : j ≠ l) : f j + f l ≤ s := by
  rw [← (h.off g).sup_eq_add]
  exact sup_le (h.le _) (h.le _)

omit [IsOrderedAddMonoid G] in
theorem mass_eq [IsOrderedAddMonoid G] {f : J → G} {s : G} [Mass G ℝ] (h : PartitionOf s f) :
    mass s = ∑ᶠ j, mass (f j) := by rw [← h.total,map_finsum _ (Set.toFinite _)]

end PartitionOf

end

theorem bulk_one {I : Type*} {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Flexible P] [Fine P] [Finite I] (b : I → P) (i : I) :
    bulk b = (∏ᶠ j : Others i, mass (b j)) * mass (b i) :=
  fp_one ..

section

variable {I : Type} [Finite I] {b : I → P} {i : I} {K : Others i → Type}
  [∀ j, Finite (K j)]

theorem dissect_others (hb : 0 ≤ b) {f : ∀ j, K j → P}
    (h : ∀ j, PartitionOf (b j.val) (f j)) {d : (∀ j, K j) → I → P}
    (here : ∀ t, d t i = b i)
    (away : ∀ t j, d t j.val = f j (t j)) : Dissection b d where
  part t := by
    refine Part.pi (fun j => ?_)
    by_cases g : j = i
    · rw [g,here]; exact Part.self (hb i)
    · have := (h ⟨j,g⟩).part (t _)
      rw [← away] at this; exact this
  ortho := by
    intro t s g
    obtain ⟨j,e⟩ := Function.ne_iff.mp g
    exact ⟨j,by rw [away,away]; exact (h j).add_le e⟩
  total := by
    classical
    let := Fintype.ofFinite (Others i)
    let : ∀ j, Fintype (K j) := fun j => Fintype.ofFinite _
    have e (j) := (h j).mass_eq
    simp only [bulk_one _ i,here,away,e,finprod_eq_prod_of_fintype,
      finsum_eq_sum_of_fintype, Fintype.prod_sum, ← Finset.sum_mul]

end

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
