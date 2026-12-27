module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DropsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Confluence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Primitive

/-!
# Push for added points
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

open Sing _root_.Topology Topology Filter

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [AddCommGroup E] [IsTopologicalAddGroup E]
variable {A : Scene X} {B : Scene E} {C : Scene Y} {t : ℕ}
variable {f : Y → E} {g : X → E} {M : Type} [AddCommGroup M]
variable {ι : Type} [Fintype ι]

open Stage.Orientation

private theorem pdOver_compactTransfer
    {S : Stage X} {T : Stage Y} {o : S.Orientation} {u : T.Orientation}
    {p : Y → X} {n : ℕ}
    (dim : ∀ x, S.dim x = n)
    (hp : IsFiniteCover p) (pr : u.Preserves o p)
    (a : CompactBetti Y ℤ) (b : Betti X M) :
    u.pdOver ℤ M a (bPull hp.continuous M b) =
      o.pdOver ℤ M ((hp.compactTransfer ℤ).H a) b := by
  rw [pdOver_eq,pdOver_eq,← trace_compactTransfer dim hp pr]
  congr 1
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp
  apply DG.cl_congr
  refine Subtype.ext ?_
  rw [IsFiniteCover.coe_compactTransfer]
  rename_i a_ _ b_ _
  change hp.transfer M (cupWith Y (.smul : ℤ →+ M →+ M) a_ _) =
    cupWith X (.smul : ℤ →+ M →+ M) (hp.compactTransfer ℤ a_) b_
  rw [IsFiniteCover.coe_compactTransfer, hp.transfer_cupWith_left]

private theorem add_points (hf : C.Feeds B t 0 f) (hg : A.Feeds B t 0 g)
    {p : ι → Y → X} (hp : ∀ i, IsFiniteCover (p i)) (hol : ∀ i, C.Hol A (p i))
    (bij : ∀ i y, Function.Bijective (C.D A (p i) y))
    {n : ℕ} (hn : ∀ x, ∑ i, Nat.card ((p i) ⁻¹' {x}) = n)
    {z : ℤ} (hz : ∀ x, ∑ i, ∑ᶠ y : ((p i) ⁻¹' {x}), f y = z • g x)
    (a : Betti X M) :
    ∑ i, hf.pour M (bPull (hp i).continuous M a) = z • hg.pour M a := by
  have := B.openLC
  have := hg.connected
  have : PathConnectedSpace E := PathConnectedSpace.of_locallyPathConnectedSpace
  have := A.t2
  have cz : Continuous (z • g) := hg.continuous.const_smul _
  have tz : Tendsto (z • g) (cocompact X) (𝓝 0) := by simpa using! hg.tends.const_smul z
  refine B.orientation.pdOver_one_ext (R := ℤ) hg.dim_tgt
    (DG.deg_sum fun _ _ => hf.deg_pour _) (by rw [DG.Deg,map_zsmul,(hg.deg_pour _).eq]) ?_
  intro x _
  rw [map_sum,map_zsmul,hg.pdOver_pour]
  simp_rw [hf.pdOver_pour]
  refine (Finset.sum_congr rfl (fun i _ => pdOver_compactTransfer hg.dim_src (hp i)
    (fun y => (hol i y).preservesAt (bij i y)) _ _)).trans ?_
  rw [← LinearMap.sum_apply, ← map_sum, transfer_sip hp hn _ _ cz tz hz,
    sip_zsmul _ _ _ hg.continuous hg.tends z rfl, map_zsmul, LinearMap.smul_apply]

omit [Fintype ι] in
private theorem certified {p : ι → Y → X} (loc : ∀ i y, ∃ k, C.LocalIso A (p i) k y)
    {n : ℕ} (hn : ∀ x, Nat.card (Σ i, {y // p i y = x}) = n ∧ n ≠ 0)
    (i : ι) : IsFiniteCover (p i) := by
  have := C.t2
  have hom : IsLocalHomeomorph (p i) := LocalHomeo.isLocalHomeomorph fun y =>
    ⟨_, (loc i y).choose_spec.toLocalIso.homeo⟩
  let L x := Σ i, {y // p i y = x}
  have finite (x) : Finite (L x) := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero
    ((hn x).1.symm ▸ (hn x).2))).2
  refine .of_proper (isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hom.continuous, ?_, fun x => Set.Finite.isCompact <| Finite.of_injective
      (fun y => (⟨i,y⟩ : L x)) (by intro a b; simp)⟩) hom
  intro U hU
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
  intro x hx
  have sec (l : L x) : ∃ k : X → Y, Tendsto k (𝓝 x) (𝓝 l.2.val) ∧
      ∀ᶠ z in 𝓝 x, p l.1 (k z) = z := by
    rcases l with ⟨j,y,rfl⟩
    obtain ⟨k,h⟩ := loc j y
    exact ⟨k, h.toLocalIso.homeo.symm_tendsto, h.right⟩

  choose k hk he using sec
  have hu (l : L x) : ∀ᶠ z in 𝓝 x, l.1 = i → k l z ∉ U := by
    by_cases hi : l.1 = i
    · subst i
      exact ((hk l).eventually <| hU.isOpen_compl.mem_nhds (fun h => hx ⟨_,h,l.2.property⟩))
        |>.mono fun _ h _ => h
    exact .of_forall fun _ h => (hi h).elim
  have hd (l m : L x) : ∀ᶠ z in 𝓝 x, k l z = k m z → l.2.val = m.2.val := by
    by_cases h : l.2.val = m.2.val
    · exact .of_forall fun _ _ => h
    have : ∀ᶠ z in 𝓝 x, k l z ≠ k m z :=
      not_frequently.mp (mt (tendsto_nhds_unique_of_frequently_eq (hk l) (hk m)) h)
    exact this.mono fun _ h e => (h e).elim
  filter_upwards [eventually_all.mpr he, eventually_all.mpr hu,
    eventually_all.mpr (fun l => eventually_all.mpr (hd l))] with z he hu hd
  let step (l : L x) : L z := ⟨_, _, he l⟩
  have inj : Function.Injective step := by
    intro l m e
    have hi := congrArg Sigma.fst e
    have h := hd l m (congrArg (fun t : L z => t.2.val) e)
    rcases l with ⟨_,_,_⟩
    rcases m with ⟨_,_,_⟩
    cases hi; cases h; rfl
  rintro ⟨y,hy,ey⟩
  obtain ⟨l,hl⟩ := ((Nat.bijective_iff_injective_and_card step).mpr
    ⟨inj,(hn x).1.trans (hn z).1.symm⟩).2 ⟨i,y,ey⟩
  have hv : k l z = y := congrArg (fun t : L z => t.2.val) hl
  exact hu l (congrArg Sigma.fst hl) (hv ▸ hy)

theorem Feeds.pour_merge_impl (hf : C.Feeds B t 0 f) (hg : A.Feeds B t 0 g)
    {p : ι → Y → X} (hol : ∀ i, C.Hol A (p i))
    (loc : ∀ i y, ∃ k, C.LocalIso A (p i) k y)
    (hn : ∃ n : ℕ, ∀ x, Nat.card (Σ i, {y // p i y = x}) = n ∧ n ≠ 0)
    {z : ℤ} (hz : ∀ x, ∑ᶠ jy : (Σ i, {y // p i y = x}), f jy.2.val = z • g x)
    (a : Betti X M) :
    ∑ i, hf.pour M (bPull (hol i).continuous M a) = z • hg.pour M a := by
  obtain ⟨n,hn⟩ := hn
  have hp := certified loc hn
  let (i : ι) (x : X) : Fintype {y // p i y = x} := ((hp i).finite x).fintype
  refine add_points hf hg hp hol (fun i y => (loc i y).choose_spec.toLocalIso.bijective)
    (n := n) ?_ ?_ a
  · intro x
    change ∑ i, Nat.card {y // p i y = x} = n
    simpa [Nat.card_eq_fintype_card] using (hn x).1
  · intro x
    change ∑ i, ∑ᶠ y : {y // p i y = x}, f y.val = _
    simpa [finsum_eq_sum_of_fintype,Fintype.sum_sigma] using hz x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
