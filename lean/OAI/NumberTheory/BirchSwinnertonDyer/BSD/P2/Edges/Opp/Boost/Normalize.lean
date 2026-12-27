module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Boost.Amplify
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact

/-!
# Restriction, amplification and limit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2.Edges.Opp.Boost

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H hiding Cut
open SharedCat
open BSD.H.Bundles ALimit

universe v

variable {A : Arith.{v}} {m : Scale} {U V : Glass A}

structure Pad (A : Arith) (m : Scale) where
  band : ℕ → Glass A
  mass_eq : ∀ n, mass (band n).obj = (m n)⁻¹

section
variable (S : Frame m U) (n : ℕ)

@[instance_reducible] def shard : Glass A where
  obj := (sat (pr (S.d n))).quot
  neutral := by exact (free_pr.mp (S.free n)).quot

lemma mass_shard : mass (shard S n).obj = size (S.d n) := by
  rw [size_pr]
  exact (mass_quot _).trans (congrArg (_ - ·) (S.free n).rat.primal.mass_sat)

def proj : U.obj ⟶ (shard S n).obj := (sat (pr (S.d n))).proj

instance : Epi (proj S n) := inferInstanceAs (Epi (sat (pr (S.d n))).proj)

lemma kernel_proj : kernelSubobject (A.η.map (proj S n)) = pr (S.d n) := by
  rw [← liftCut_kernel]
  exact (congrArg liftCut (Subobject.kernel_proj _)).trans (S.free n).rat.primal.liftCut_sat

def sift (x : Cut U) : Cut (shard S n) :=
  du _ (pushCut (proj S n) (pr x))

lemma sift_bot : sift S n ⊥ = ⊥ := by
  change Subobject.push (A.η.map (proj S n)) ⊤ = ⊤
  rw [Subobject.push_top,Subobject.image_eq_top_iff]
  infer_instance

lemma sift_top : sift S n ⊤ = ⊤ :=
  Subobject.push_bot (A.η.map (proj S n))

lemma sift_inf (x y : Cut U) : sift S n (x ⊓ y) = sift S n x ⊓ sift S n y :=
  Subobject.push_sup _ (pr x) (pr y)

lemma size_sift (x : Cut U) :
    size (sift S n x) = size (S.d n ⊓ x) := by
  rw [size_pr,mass_shard]
  change size _ - size (pushCut (proj S n) (pr x)) = _
  rw [size_pushCut,pullCut,Subobject.pull_bot,kernel_proj,← dirDist,
    ← dirDist_pr,dirDist,sub_sub_cancel]

lemma rat_sift {x : Cut U} (h : Ratl x) : Ratl (sift S n x) :=
  h.primal.push _

lemma cost_sift {x : Cut U} (h : Ratl x) : cost (sift S n x) ≤ cost x :=
  neg_le_neg (h.primal.cutDeg_le_push _)

lemma sift_onto (T : Frame m V) (f : Drop U V) (h : Onto S T f) :
    ∃ g : Drop (shard S n) (shard T n),
      ∀ x, pre g (sift T n x) = sift S n (pre f x) := by
  have he : (sat (pr (S.d n))).pull f.emb = sat (pr (T.d n)) := by
    rw [← (S.free n).rat.primal.sat_pull]
    congr 1
    refine Subobject.push_injective (A.η.map f.emb) ?_
    rw [pullCut, Subobject.push_pull,← Subobject.push_top, inf_comm]
    exact (h n).symm
  let q := Subobject.quotMap f.emb (Subobject.push_le_iff_le_pull.mpr he.ge)
  have qm : Mono q := (Subobject.mono_quotMap_iff ..).mpr he
  have eq : proj T n ≫ q = f.emb ≫ proj S n := Subobject.proj_quotMap ..
  exact ⟨⟨q⟩, fun x =>
    (pushCut_comp (proj T n) q (pr x)).symm.trans
      ((congrArg (pushCut · (pr x)) eq).trans (pushCut_comp ..))⟩

end

namespace Pad

variable (P : Pad A m) (S : Frame m U)

abbrev piece (n : ℕ) : Glass A := shard S n ⧓ P.band n

lemma mass_piece (n : ℕ) :
    mass (P.piece S n).obj = size (S.d n) / m n :=
  (mass_tensor (shard S n).obj _).trans (by rw [mass_shard,mass_eq,div_eq_mul_inv])

@[instance_reducible] def batch : Batch A where
  rep i := (P.piece S i.down).obj
  bundle _ := inferInstance
  bound := by
    obtain ⟨a,ha⟩ := S.small
    exact ⟨a+1,(tendsto_uf.mpr (ha.lim.congr fun i => (P.mass_piece S i).symm)).eventually
      (ge_mem_nhds (lt_add_one a))⟩
  h0 := by
    refine Tail.of_zero 0 ?_
    simp [H0_neutral]
  h1 := by
    exact Tail.of_zero 0 (tendsto_const_nhds.congr fun _ => (H1_neutral _ le_rfl).symm)

def sample (n : ℕ) (x : Cut U) : Cut (P.piece S n) :=
  lc (sift S n x) (P.band n)

variable [FrameCompat A] (r : Stock A)

@[instance_reducible] def box : Glass r.arith where
  obj := r.F.obj (P.batch S)
  neutral := r.neutral _ (.of_forall fun i =>
    inferInstanceAs (Neutral (P.piece S i.down).obj))

def keep (x : Series U) : Cut (P.box S r) :=
  du _ (r.cut (P.batch S) (fun i => pr (P.sample S i.down (x i.down))))

lemma bot : P.keep S r (fun _ => ⊥) = ⊥ :=
  (r.cut_congr _ (.of_forall fun i => congrArg pr
    (show lc (sift S i.down ⊥) (P.band i.down) = ⊥ by simp [sift_bot]))).trans (r.cut_top _)

lemma top : P.keep S r (fun _ => ⊤) = ⊤ :=
  (r.cut_congr _ (.of_forall fun i => congrArg pr
    (show lc (sift S i.down ⊤) (P.band i.down) = ⊤ by simp [sift_top]))).trans (r.cut_bot _)

lemma inf (x y : Series U) :
    P.keep S r (fun n => x n ⊓ y n) = P.keep S r x ⊓ P.keep S r y := by
  refine Eq.trans ?_ (r.cut_sup ..)
  refine r.cut_congr _ (.of_forall fun i => ?_)
  exact congrArg pr
    ((congrArg (lc · (P.band _)) (sift_inf S i.down _ _)).trans (lc_inf ..))

lemma size_go (x : Series U) :
    m.Goes (fun n => size (S.d n ⊓ x n)) (size (P.keep S r x)) := by
  rw [size_pr]
  have h := r.tendsto_size (P.batch S) (fun i => pr (P.sample S i.down (x i.down)))
  refine (tendsto_uf.mp ((r.tendsto_mass (P.batch S)).sub h)).congr fun n =>
    (size_pr (P.sample S n (x n))).symm.trans ?_
  rw [sample,size_lc,size_sift,dim_mass,mass_eq,div_eq_mul_inv]

lemma bill (x : Series U) (c : ℝ)
    (h : ∀ᶠ n in ultra, Ratl (x n) ∧ cost (x n) ≤ m n * c) :
    Ratl (P.keep S r x) ∧ cost (P.keep S r x) ≤ c := by
  rw [cost,neg_le]
  refine r.le_cut _ _ tendsto_const_nhds ?_
  refine eventually_map.mpr (h.mono fun n hn => ⟨?_, neg_le.mp ?_⟩)
  · exact (rat_sift S n hn.1).lc _
  · change cost (lc (sift S n (x n)) (P.band n)) ≤ _
    rw [cost_lc (rat_sift S n hn.1),dim_mass,mass_eq,← div_eq_mul_inv]
    exact (div_le_iff₀' (m.pos n)).mpr ((cost_sift S n hn.1).trans hn.2)

lemma drop (T : Frame m V) (f : Drop U V) (h : Onto S T f) :
    ∃ d : Drop (P.box S r) (P.box T r),
      ∀ x, pre d (P.keep T r x) = P.keep S r (fun n => pre f (x n)) := by
  choose g hg using (fun n => sift_onto S n T f h)
  let d n := g n ⧓ₑ reflDrop (P.band n)
  let e : P.batch T ⟶ P.batch S := ⟨fun i => (d i.down).emb⟩
  refine ⟨@Drop.mk _ _ _ _ (r.mono_map e (.of_forall fun i => (d i.down).mono)), fun x => ?_⟩
  refine (r.cut_pushCut e _).symm.trans (r.cut_congr _ (.of_forall fun i => ?_))
  exact congrArg pr (show pre (d i.down) (P.sample T i.down (x i.down))
      = P.sample S i.down (pre f (x i.down)) by
    simp only [d,sample,lc,pre_pair_plus,hg,pre_refl])

end Pad
end BSD.P2.Edges.Opp.Boost

end OAI.NumberTheory.BirchSwinnertonDyer
