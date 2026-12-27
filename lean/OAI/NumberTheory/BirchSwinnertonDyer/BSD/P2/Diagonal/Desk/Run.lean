module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JoinProbes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sample.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.GridChoice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along.Gluing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Choosing multiplication samples

One run at tolerance η is the data of an arithmetic join,
a window and fixed grid of curve choices; and in each arithmetic
instance n, compatible choices of arithmetic slots.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Desk

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat SharedCat.FM Filter Topology

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]

variable {ι : Type} [Fintype ι]
  {P : ι → Pencil} {T : Panel P C} {m : Pole} {a : ℚ}

abbrev rate (_D : Desk T m a) := (a:ℝ)^Fintype.card ι

structure Run (D : Desk T m a) (η : ℝ) where
  small : η < 1
  J : Join D.wire D.rate
  pair (n : ℕ) : J.T.SampleSet n m
  ratio : Tendsto (fun n => (pair n).t / J.T.z n) atTop (𝓝 ((1-η/2)^2))
  s : Window a η
  ready i : ((J.duet D.X).duo i).Ready s
  X : D.Strip s.a s.nx
  Y : D.Strip s.b s.ny
  aligned i t : (X.k i t).x = (Y.k i t).x
  points : ι → Fin s.ny ↪ ℕ
  slots (n : ℕ) : Fin (pair n).b ↪ ℕ


namespace Run

private def belt (D : Desk T m a) {t : ℝ} {l : ℕ} (x : ℕ → Tick)
    (ht : 0 < t) (le : t • Pole.H ≤ m) (hc : l * t = m.width)
    (hw : ∀ i, (x i).pole.width = t) (hf : ∀ i, (x i).pole ⊓ m = 0)
    (hd : Pairwise fun i j => (x i).pole ⊓ (x j).pole = 0) :
    D.Belt (t • Pole.H) l where
  slot i :=
    ⟨_, (x i).nonneg,(x i).isAnchor, by simp [hw], _, D.lengths_wire⟩
  disj := hd
  fits i := by
    refine ⟨le,fun z (h : (x i).pole z ≠ 0) => le_antisymm ?_ (le z)⟩
    have hi : (x i).pole z ⊓ m z ≤ 0 := by
      change ((x i).pole ⊓ m) z ≤ 0
      rw [hf]; exact le_rfl
    have hm : m z ≤ 0 :=
      (min_le_iff.mp hi).resolve_left (fun h' => h (le_antisymm h' ((x i).nonneg z)))
    exact hm.trans ((smul_nonneg ht.le Pole.H_nonneg) z)
  pos := by simpa
  count := by simpa

variable {D : Desk T m a} {η : ℝ} (r : D.Run η) (n : ℕ)

abbrev qx := (r.pair n).t • Pole.H

abbrev qy := (r.pair n).s • Pole.H


lemma z_le : r.J.zH n ≤ m := (r.pair n).master

lemma qx_le : r.qx n ≤ r.J.zH n :=
  smul_le_smul_of_nonneg_right (r.pair n).upper Pole.H_nonneg

lemma qy_le : r.qy n ≤ r.qx n :=
  smul_le_smul_of_nonneg_right (r.pair n).s_lt.le Pole.H_nonneg

def A : D.Belt (r.qx n) (r.pair n).a :=
  belt D _ (r.pair n).t_pos ((r.qx_le n).trans (r.z_le n)) (r.pair n).mul_t
    (r.pair n).widthX (r.pair n).freshX (r.pair n).disjX

def B : D.Belt (r.qy n) (r.pair n).b :=
  belt D _ (r.pair n).s_pos ((r.qy_le n).trans ((r.qx_le n).trans (r.z_le n))) (r.pair n).mul_s
    (r.pair n).widthY (r.pair n).freshY (r.pair n).disjY

lemma dX (l) : ((r.A n).slot l).d = ((r.pair n).X l).pole := by rfl
lemma dY (l) : ((r.B n).slot l).d = ((r.pair n).Y l).pole := by rfl

lemma counts : (r.pair n).a ≤ (r.pair n).b := by
  have h : (↑(r.pair n).a : ℝ) ≤ (↑(r.pair n).b : ℝ) := by
    rw [← mul_le_mul_iff_left₀ (r.pair n).t_pos,(r.pair n).mul_t, ← (r.pair n).mul_s]
    exact mul_le_mul_of_nonneg_left (r.pair n).s_lt.le (Nat.cast_nonneg _)
  exact_mod_cast h

abbrev I := Points ι r.s.ny
abbrev Idx := Grid ι (r.pair n).b r.s.ny

abbrev point (j : r.I) (i : ι) := r.points i (j i)

open Classical

@[expose] def back := (r.Y.split (r.B n) (r.slots n) r.points).choose

@[expose] def sample : Sample D.V where
  D := D.block (r.qx n) r.s.a
  pos := r.X.pos_block (r.A n)
  I := r.Idx n
  e j := r.X.take (r.A n) (r.slots n j.1) (r.point j.2)
  proj j := r.Y.take (r.B n) (r.slots n j.1) (r.point j.2) ≫ r.back n j
  idem := (r.Y.split (r.B n) (r.slots n) r.points).choose_spec.2.1
  orth ne := (r.Y.split (r.B n) (r.slots n) r.points).choose_spec.2.2 ne
  proj_sum := (r.Y.split (r.B n) (r.slots n) r.points).choose_spec.1

abbrev smallPole : Rectangle ι := rect (r.qx n) r.s.a

lemma small_le : r.smallPole n ≤ rect m a :=
  r.X.le_rect (r.A n)

abbrev smallCut : Subobject D.V := T.W.cut (r.small_le n)

abbrev incl : (r.sample n).D ⟶ D.V := T.W.incl (r.small_le n)

lemma len_sample :
    len (r.sample n).D = (r.s.a:ℝ)^Fintype.card ι * (r.pair n).t := by
  refine (D.len_block (r.A n).pos.le r.X.pos.le).trans ?_
  simp [qx]

lemma size_smallCut :
    size (r.smallCut n) = len (r.sample n).D :=
  T.W.size_cut _

lemma incl_e (j) : r.incl n ≫ (r.sample n).e j = 𝟙 _ :=
  r.X.take_retract (r.A n) _ _

lemma incl_mu : (r.incl n ▷ D.V) ≫ (r.sample n).mu = 𝟙 _ := by
  rw [Sample.mu,Preadditive.comp_sum, ← tensorHom_id]
  simp only [tensorHom_comp_tensorHom,incl_e,Category.id_comp,id_tensorHom]
  let F := tensorLeft (r.sample n).D
  change ∑ i, F.map _ = 𝟙 _
  rw [← F.map_sum,(r.sample n).proj_sum,F.map_id]

lemma tendsto_small :
    Tendsto (fun t => len (r.sample t).D) Join.filter (𝓝 0) := by
  have h : Tendsto (fun t => (r.pair t).t) Join.filter (𝓝 0) :=
    squeeze_zero (fun t => (r.pair t).t_pos.le) (fun t => (r.pair t).upper)
      (r.J.T.z_tendsto.mono_left Join.filter_le)
  simpa only [len_sample,mul_zero] using h.const_mul ((r.s.a:ℝ)^Fintype.card ι)

end Run


/-! ## Runs with common arithmetic restriction -/

lemma runs [SymmetricCategory C] (D : Desk T m a) (hm : Pole.H ≤ m)
    (hs : D.wire.square.IsSharp (D.rate ^ 2)) :
    ∃ J K, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ r : D.Run (Duet.beta K δ),
      r.J = J ∧ r.s.δ = δ ∧ r.s.K = K := by
  have hr : 0 < D.rate := pow_pos (by exact_mod_cast D.tall) _
  obtain ⟨tube,samples,glue⟩ := Along.exists_tubeSeq
  let J : Join D.wire D.rate := ⟨tube,D.lengths_wire,hs,glue D.wire hr D.lengths_wire hs⟩
  obtain ⟨K,_,h⟩ := (J.duet D.X).sharp D.tall
  refine ⟨J,K,?_⟩
  filter_upwards [h,(Duet.beta_zero K).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with δ hw small
  obtain ⟨s,hd,e,h⟩ := hw _ le_rfl
  obtain ⟨pair,ratio⟩ := samples m hm _ (half_pos s.eta_pos) (by linarith)
  obtain ⟨X,Y,aligned⟩ := strips (D := D) s
  exact ⟨⟨by linarith, J,pair,ratio,s,h,X,Y,aligned,
    fun _ => Fin.valEmbedding,fun _ => Fin.valEmbedding⟩,rfl,hd,e⟩

/-! ## Choosing runs on all axes, with sampling success -/

omit [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]
  [Length.Complete C] in
private lemma adequate {G : Type} [Fintype G] [Nonempty G] {V W : C}
    (hp : 0 < len V) (bal : Fintype.card G * len W = len V)
    (f : G → (V ⟶ W)) (g : G → (W ⟶ V)) (h : ∑ j, f j ≫ g j = 𝟙 V)
    (U : Subobject V) :
    ∃ j, len W / len V * size U ≤ rk (U.arrow ≫ f j) := by
  have hs : U.arrow = ∑ j, (U.arrow ≫ f j) ≫ g j := by
    simp only [Category.assoc, ← Preadditive.comp_sum,h,Category.comp_id]
  by_contra! h
  apply lt_irrefl (size U)
  calc
    _ = rk U.arrow := ((rk_eq_len_source_iff _).mpr (by infer_instance)).symm
    _ ≤ ∑ j, rk ((U.arrow ≫ f j) ≫ g j) :=
      (congrArg rk hs).le.trans (rk_sum_le ..)
    _ < ∑ _ : G, len W / len V * size U :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ =>
        (rk_comp_le_left ..).trans_lt (h j))
    _ = size U := by
      rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,← mul_assoc,
        ← mul_div_assoc,bal, div_self hp.ne', one_mul]

open scoped Classical
variable [SymmetricCategory C]
variable {D : Desk T m a} {I : Type} [Fintype I]

omit [Length.Complete C] in
private lemma hit {G : Type} [Fintype G] [Nonempty G] {V W : C}
    (hp : 0 < len V) (bal : Fintype.card G * len W = len V)
    (f : I → G → (V ⟶ W)) (U : Subobject (tensorPi (fun _ : I => V)))
    (split : ∀ i, ∃ g : G → (W ⟶ V), ∑ j, f i j ≫ g j = 𝟙 V) :
    ∃ j : I → G, len (tensorPi (fun _ : I => W)) / len (tensorPi (fun _ : I => V)) *
      size U ≤ rk (U.arrow ≫ tensorPi.map (fun i => f i (j i))) := by
  choose g hg using split
  refine adequate ?_ ?_ (fun (j : I → G) => tensorPi.map (fun i => f i (j i)))
    (fun j => tensorPi.map (fun i => g i (j i))) ?_ U
  · rw [len_tensorPi]; exact Finset.prod_pos (fun _ _ => hp)
  · rw [len_tensorPi, len_tensorPi, Fintype.card_fun]
    simp only [Nat.cast_pow, Finset.prod_const, Finset.card_univ, ← mul_pow,
      bal]
  · simp only [tensorPi.map_map]
    rw [← Sample.tensor_sum (fun i k => f i k ≫ g i k)]
    simp [hg]

lemma redraw {η : ℝ} (r : D.Run η) (S : Finset (Subobject (tensorPi (fun _ : I => D.V)))) :
    ∃ ρ : I → D.Run η, (∀ i, ∃ pt sl, ρ i = {r with points := pt, slots := sl}) ∧
      ∀ᶠ n in Join.filter, ∀ U ∈ S, (Sample.product (fun i => (ρ i).sample n)).Success U := by
  let good (n : ℕ) (k : I → ℕ) (x : I × ι → ℕ) (U : ↥S) : Prop :=
    len (tensorPi (fun _ : I => D.block (r.qx n) r.s.a)) /
      len (tensorPi (fun _ : I => D.V)) * size U.val ≤
      rk (U.val.arrow ≫ tensorPi.map (fun i => r.X.take (r.A n) (k i) (fun h => x (i,h))))
  obtain ⟨e,b,g⟩ := choose_grids Join.filter r.s.counts r.counts good
    (fun n k x U => by
      have : Nonempty (Grid ι (r.pair n).a r.s.nx) :=
        ⟨⟨⟨0,(r.A n).count_pos⟩, fun _ => ⟨0,r.X.count_pos⟩⟩⟩
      obtain ⟨j,h⟩ := hit D.pos_V (r.X.card_grid (r.A n))
        (fun i => r.X.line (r.A n) (k i) (fun t => x (i,t))) U.val
        (fun i => (r.X.split _ _ _).imp (fun _ h => h.1))
      exact ⟨fun i => (j i).1, fun z => (j z.1).2 z.2, h⟩)
  refine ⟨fun i => {r with points := fun t => e (i,t), slots := fun n => b n i},
    fun _ => ⟨_,_,rfl⟩, ?_⟩
  filter_upwards [g] with n hn U hU j
  exact hn (fun i => (j i).1) (fun z => (j z.1).2 z.2) ⟨U,hU⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Desk
