module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Duality
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Track.TrackReal
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Multi
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TensorBasic

/-!
# Retrace localization

Cup (reversal) and track cap (boundary rerouting).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open _root_.CategoryTheory AG LatticeModifications Step Fix

variable {n : ℕ} {E : Type} {U V : Word n E}

private lemma depth_return (a : Idxs U) (i : ℕ) (h : i ≤ U.length) :
    (Idxs.dual U a).wt + a.depth i =
      (Idxs.dual U a).depth ((dual U).length - i) := by
  rw [length_dual]
  induction i with
  | zero => rw [Idxs.wt,length_dual]; simp
  | succ i ih =>
    let j := U.length - (i+1)
    have e : U.length - i = j + 1 := by unfold j; omega
    rw [a.depth_succ_coords i h, ← add_assoc, ih (by omega), e,
      Idxs.depth_succ_coords _ j (by rw [length_dual]; unfold j; omega)]
    have u : U.length - 1 - j = i := by unfold j; omega
    simp only [Idxs.coords_dual]
    simp only [Step.dual,List.getElem_map,List.getElem_reverse,Idxs.length_coords,u]
    funext e k
    simp [Pi.add_apply,delta_rev,add_assoc,j]

private lemma weight_sum (a : Idxs U) :
    a.wt = ∑ i, (U.get i).delta (a i).val := by
  let f (i : Fin (U.length+1)) := a.depth i
  apply add_left_cancel (a := ∑ i : Fin U.length, f i.castSucc)
  change _ + f (Fin.last _) = _
  rw [← Fin.sum_univ_castSucc,Fin.sum_univ_succ,show f 0 = 0 from a.depth_zero,
    zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => a.depth_succ _ j.isLt)

private lemma reroute_wt {P : Set E} {r : ℕ}
    (t : Track r P true U) (u : Track r P true V) (a : Idxs V) :
    a.wt + (t.reroute u a).wt = 0 := by
  obtain ⟨x,rfl⟩ := u.index.surjective a
  let := Fintype.ofEquiv _ t.pos.symm
  rw [Track.reroute_index,weight_sum,weight_sum,
    ← u.pos.sum_comp,← t.rev.pos.sum_comp,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Track.index_val, Track.index_val, Track.get, Track.get]
  change (u.step i).delta _ + (u.step i).rev.delta _ = _
  funext e k; simp [delta_rev]

section
variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  [Finite E]

private def InStep (t : Retrace p k U V) (g : Idxs U → Idxs V) : Prop :=
  ∀ a, fixedChain p k a ≫ t.back =
    fixedChain p k (a ⊕ₜ g a) ≫ chain.right ..

private lemma lead (a : Idxs U) (b : Idxs V) :
    fixedChain p k a =
      fixedChain p k (a ⊕ₜ b) ≫ chain.left .. := by
  apply chain.hom_ext_of_le
  intro i hi
  change fixedChain p k a ≫ chain.vertex _ _ _ i =
    fixedChain p k (a ⊕ₜ b) ≫ chain.vertex _ _ _ (min i U.length)
  rw [min_eq_left hi, fixedChain_vertex,fixedChain_vertex, Idxs.depth_join_left _ _ hi]

private lemma outward_inStep :
    InStep p k (outward p k U) (Idxs.dual U).symm := by
  rintro b
  obtain ⟨a,rfl⟩ := (Idxs.dual U).surjective b
  rw [Equiv.symm_apply_apply]
  apply chain.hom_ext_of_le
  intro i hi
  change fixedChain p k _ ≫ chain.vertex _ _ _ ((dual U).length - i) =
    fixedChain p k _ ≫ chain.vertex _ _ _ ((dual U).length + i)
  rw [fixedChain_vertex,fixedChain_vertex, Idxs.depth_join_right,depth_return a i hi]

private lemma track_inStep {P : Set E} {r : ℕ}
    (t : Track r P true U) (u : Track r P true V) :
    InStep p k (Track.retrace t u p k) (t.reroute u) := by
  intro a
  apply t.rev.chain_ext
  · rw [Category.assoc, Retrace.src,lead p k a (t.reroute u a),
      Category.assoc, Category.assoc, chain.condition]
  · rw [Category.assoc, Retrace.tgt, Category.assoc, chain.right_tgt,
      fixedChain_src,fixedChain_tgt, Idxs.wt_join,reroute_wt]

variable [BM (Space k)] [Biv (Space k)] [ProperCancel (Space k)]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E] [PairProper p k n E]

omit [Finite E] in
lemma retrace_proper (t : Retrace p k U V) : t.lobe.Proper :=
  .of_comp (g := pair.fst .. ≫ chain.src ..) (by rw [Lobe.pairOut_src]; exact chain.src_proper ..)
    ((pair.fst_proper ..).comp (chain.src_proper ..)).rep

variable [CorrMatrix p k n E]
  {K : Type 1} [Field K] {φ : A (torus p k n E) →+* K} {ι : Frac n E ℚ →+* K}

private lemma retrace_loc (H : LocFormula φ ι) (t : Retrace p k U V)
    (g : Idxs U → Idxs V) (hg : InStep p k t g)
    {Y : Space k} {h : Y ⟶ chain p k U} {f : Y ⟶ torus p k n E}
    {P : IsPullback h f (chain.src ..) (input ..)}
    {s : Idxs U → (torus p k n E ⟶ Y)} {e : ∀ a, s a ≫ f = 𝟙 _}
    (hx : Op.Expansion φ ((chain.orient ..).base P) s e
      (fun a => (ι (total (z ℚ) a))⁻¹))
    (hs : ∀ a, s a ≫ h = fixedChain p k a) :
    t.Localizes g := by
  intro a b i
  apply ι.injective
  refine (H.loc_ofOp (chain.orient_strong ..).degree (retrace_proper p k t).into
    t.lobe.pairIn_src hx (fun _ => i) (fun j => j ⊕ₜ g j) ?_ ?_ _ _).trans ?_

  · intro j
    rw [← Category.assoc,hs]
    change fixedChain p k j ≫ chain.src .. ≫ chain.nil .. = _
    apply (cancel_mono (chain.src ..)).mp
    rw [Category.assoc, Category.assoc, chain.nil_src,Category.comp_id,fixedChain_src,fixedChain_src]
  · intro j
    rw [← Category.assoc,hs]
    change fixedChain p k j ≫ t.loop = _
    apply chain.append_ext
    · rw [Category.assoc,t.loop_left,Category.comp_id]
      exact lead p k j _
    · rw [Category.assoc,t.loop_right]
      exact hg j
  · simp only [total_join,map_mul,true_and,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
    rw [Fintype.sum_eq_single a]
    · simp only [true_and]
      split
      · have h := (map_ne_zero ι).mpr (total_ne_zero (z_injective ℚ) a)
        rw [mul_comm (ι (total (z ℚ) a)),mul_assoc,mul_inv_cancel₀ h,mul_one]
      · rw [mul_zero,map_zero]
    · exact fun _ h => ite_eq_right (h ∘ And.left)

end

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  [Finite E] [Grass.API] [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]
  [GrassChowAPI k] [FlatBasic k] [GrassExpansionAPI k] [ProperCancel (Space k)]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E] [PanelNormalization p k n E]
  [PairProper p k n E] [CorrMatrix p k n E] [MatrixFormula p k n E]

private lemma retrace_loc_impl (t : Retrace p k U V)
    (g : Idxs U → Idxs V) (hg : InStep p k t g) :
    t.Localizes g := by
  obtain ⟨K,hK,φ,ι,H⟩ := MatrixFormula.exists_formula (p := p) (k := k) (n := n) (E := E)
  obtain ⟨Y,h,f,P⟩ := obtain_pb (chain.src p k U) (input p k n E)
  let s a := P.lift (fixedChain p k a) (𝟙 _) (by rw [Category.id_comp,fixedChain_src])
  have hs a : s a ≫ h = fixedChain p k a := P.lift_fst ..
  exact retrace_loc p k H.toLocFormula t g hg
    (multi_fixed P (fun _ => P.lift_snd ..) hs H.chern) hs

variable (n E) in
theorem cupReal : CupReal p k n E :=
  fun _ h => realizes_geoCup h (retrace_loc_impl p k _ _ (outward_inStep p k))

theorem track_retrace_loc {P : Set E} {r : ℕ}
    (t : Track r P true U) (u : Track r P true V) :
    (Track.retrace t u p k).Localizes (t.reroute u) :=
  retrace_loc_impl p k _ _ (track_inStep p k t u)

variable (n E) in
theorem reversals [CorrMatrixLaws p k n E] : HasReversals p k n E := by
  have h {A B : Word n E} (u : Retrace p k A B) : Retraces p k n E u.make :=
    ⟨u, (retrace_proper ..).into, u.lobe.rel_create _⟩
  intro r P A t
  refine ⟨?_, ?_, ⟨_, h (outward p k A), cupReal (p := p) (k := k) n E _ t.down⟩,
    ⟨_, h (t.retrace t p k), t.realizes_cap t (track_retrace_loc p k t t)⟩⟩
  · rw [qmap_cup]
    exact intertwines_cup
  · change Intertwines ((t.cap t).map (algebraMap ℚ ℂ))
    rw [Track.map_cap]
    exact t.intertwines_cap t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
