module
public import OAI.NumberTheory.BSD.C06.Diagonal.Build
import OAI.NumberTheory.BSD.C04.Face.Basis
import OAI.NumberTheory.BSD.C04.Herm.Topology
import OAI.NumberTheory.BSD.C05.Mark.Basic

/-!
# Errors tend to zero at the diagonal scale

Simultaneous face capacity controls both sides of a near-isomorphism:
base-width object to enlarged-width quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06.Diagonal.Scale

open ShaFiniteness Stage Obj HeckeWeil.AR Filter Topology Pulse

def edge : Filter Scale := comap eps (𝓝[>] 0)

instance : edge.NeBot := by
  apply comap_neBot
  intro s hs
  obtain ⟨x,hx,hx'⟩ := Filter.nonempty_of_mem (inter_mem hs (Ioo_mem_nhdsGT zero_lt_one))
  exact ⟨⟨x,hx'.1,hx'.2⟩, hx⟩

lemma limit_eps : Tendsto eps edge (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

def Normal (α : Type) (f : Scale → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun d => f d / (d.σ α : ℝ)) edge (𝓝 a)

variable {α : Type} {f g : Scale → ℝ} {a : ℝ}

lemma Normal.congr (hf : Normal α f a) (h : ∀ᶠ d in edge, f d = g d) :
    Normal α g a := by
  refine Tendsto.congr' ?_ hf
  filter_upwards [h] with d hd
  rw [hd]

lemma Normal.diff (hf : Normal α f a) (hg : Normal α g a) :
    Normal α (fun d => f d - g d) 0 := by
  simpa only [Normal, sub_div, sub_self] using Tendsto.sub hf hg

lemma Normal.add (hf : Normal α f 0) (hg : Normal α g 0) :
    Normal α (fun d => f d + g d) 0 := by
  simpa only [Normal, add_div, add_zero] using Tendsto.add hf hg

lemma Normal.zero (h : ∀ d, f d = 0) : Normal α f 0 := by
  simp [Normal, h]

lemma σ_cast (d : Scale) (α : Type) : 0 < (d.σ α : ℝ) := by exact_mod_cast d.σ_pos α

lemma Normal.smaller (hf : Normal α f 0) (h₀ : ∀ d, 0 ≤ g d) (h : ∀ d, g d ≤ f d) :
    Normal α g 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
    (fun d => div_nonneg (h₀ d) (d.σ_cast _).le)
    (fun d => div_le_div_of_nonneg_right (h d) (d.σ_cast _).le)

lemma Normal.small (hf : Normal α f 0) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ d in edge, f d < t * (d.σ α : ℝ) :=
  (Tendsto.eventually hf (gt_mem_nhds ht)).mono fun d => (div_lt_iff₀ (d.σ_cast _)).mp

variable {β : Type} [Finite α] [Finite β] (e : α ↪ β)
  {C : Stage} {c : ℝ} (W : WallSys (α ⊕ β) ℚ C c)
  {B : Herm β ℚ}

lemma base_delta (d : Scale) :
    (d.base α B).delta = d.σ α * B.delta := by
  change ((d.narrow α).block B).delta = _
  rw [Herm.delta_block, narrow_delta]

lemma limit_base (B : Herm β ℚ) :
    Normal α (fun d => (W.obj (d.base α B)).vol) (c * B.delta) := by
  refine Tendsto.congr ?_ tendsto_const_nhds
  intro d
  beta_reduce
  rw [W.vol, base_delta, map_mul, eq_div_iff (d.σ_cast α).ne']
  rw [mul_assoc, mul_comm (B.delta : ℝ)]
  rfl

lemma base_high (hp : B.PD) :
    ∀ᶠ d in edge, (d.base α B - (d.face e).cost).PD := by
  let q := (1 : Herm α ℚ).pad e
  have t : Tendsto (fun d => B - (d.eps - d.eps ^ 3) • q) edge (𝓝 B) := by
    simpa using (tendsto_const_nhds (x := B)).sub ((limit_eps.sub (limit_eps.pow 3)).smul
      (tendsto_const_nhds (x := q)))
  exact (t.eventually hp.eventually).mono fun d => d.minus_pd e

lemma loft_high (hp : B.PD) (H) (b) :
    ∀ᶠ d in edge, (d.loft e B H b - (d.face e).cost).PD := by
  filter_upwards [base_high e hp] with d hd
  rw [loft, add_sub_right_comm]
  exact hd.add_nonneg (WallPos.weight_nonneg _)

private lemma limit_push (B : Herm β ℚ) (H) (b) :
    Tendsto (fun d => (d.loft e B H b).push (fold e)) edge (𝓝 B) := by
  let t (U : Herm β ℚ) : Tendsto (fun d => d.eps ^ 2 • U) edge (𝓝 0) := by
    simpa using (limit_eps.pow 2).smul (tendsto_const_nhds (x := U))
  simp_rw [loft, Herm.push_add, show ∀ d : Scale, d.base α B = (d.narrow α).block B from fun _ => rfl,
    fold_narrow, fold_advance]
  simpa using ((t (echo e)).add (tendsto_const_nhds (x := B))).add
    (t (remainder e (posPart H).val))

variable [FaceCutGap] [C.Strict]

lemma limit_quot (hp : B.PD) (H) (b) :
    Normal α (fun d => (W.faceCut (d.face e) (d.loft e B H b)).quot.vol)
      (c * B.delta) := by
  have t : Tendsto (fun d =>
      (1 - d.eps) ^ Nat.card α * ((d.loft e B H b).push (fold e)).delta)
      edge (𝓝 B.delta) := by
    simpa using (((tendsto_const_nhds (x := (1:ℚ))).sub limit_eps).pow (Nat.card α)).mul
      (Herm.continuous_delta.continuousAt.tendsto.comp (limit_push e B H b))
  have hc : Continuous (algebraMap ℚ ℝ) := by fun_prop
  refine Tendsto.congr' ?_ (((hc.tendsto _).comp t).const_mul c)

  filter_upwards [loft_high e hp H b] with d hd
  simp only [Function.comp_apply]
  rw [W.vol_quot_faceCut _ hd, (d.tangent e).cap_eq, gram_ratio, eq_div_iff (d.σ_cast α).ne']
  change _ * _ * algebraMap ℚ ℝ (d.σ α) = _
  rw [mul_assoc, ← map_mul, bite, mul_pow, σ, mul_right_comm (_ ^ _)]

lemma limit_ground (hp : B.PD) :
    Normal α (fun d => (W.faceCut (d.face e) (d.base α B)).quot.vol) (c * B.delta) := by
  apply (limit_quot e W hp 0 true).congr
  filter_upwards with d
  rw [loft, posPart_zero, map_zero, map_zero, add_zero]

lemma gate_ker (d : Scale) (hi : (d.base α B - (d.face e).cost).PD) (H) (b) :
    (d.gate e W B H b).ker = W.faceCut (d.face e) (d.base α B) := by
  change ((W.D _).run _ _).comap (Cut.proj _).ker = _
  rw [Cut.ker_proj]
  exact W.comap_faceCut _ hi (d.free e b (posPart H)) rfl

lemma kernel_small_of_pd (hp : B.PD) (H) (b) :
    Normal α (fun d => len (d.gate e W B H b).ker) 0 := by
  apply ((limit_base W B).diff (limit_ground e W hp)).congr
  filter_upwards [base_high e hp] with d hi
  rw [gate_ker e W d hi, Cut.vol_quot, sub_sub_cancel]

lemma cokernel_small (hp : B.PD) (H) (b) :
    Normal α (fun d => gap ⊤ (d.gate e W B H b).range) 0 := by
  apply ((limit_quot e W hp H b).diff (limit_ground e W hp)).congr
  filter_upwards [base_high e hp] with d hi
  rw [gap_eq, top_inf_eq, ← Hom.map_top, Hom.len_map, gate_ker e W d hi, gap_eq, top_inf_eq,
    (W.faceCut _ (d.base α B)).vol_quot]
  rfl

omit [FaceCutGap] in
lemma base_empty (d : Scale) (hn : ¬B.PD) :
    (⊤ : (W.obj (d.base α B)).Cut) = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [Cut.len_bot]
  change 0 = (W.obj _).vol
  rw [W.vol, base_delta, Herm.delta_of_not hn, mul_zero, map_zero, mul_zero]

lemma kernel_small (B : Herm β ℚ) (H) (b) :
    Normal α (fun d => len (d.gate e W B H b).ker) 0 := by
  by_cases hp : B.PD
  · exact kernel_small_of_pd e W hp H b
  refine Normal.zero fun d => ?_
  rw [show (d.gate e W B H b).ker = ⊥ from eq_bot_iff.mpr (le_top.trans (base_empty W d hp).le), Cut.len_bot]

section Candidate

variable {M : MarkAlg} {k : C.Scalars Kalg} (X : Input M k α β)
  {A : Herm β ℚ}

omit [FaceCutGap] in
lemma num_value_zero (d : Scale) {s : M.Lbl α} (h : A + s.wt.pad e = B)
    (hn : ¬B.PD) (x : d.family X A) (J) :
    (d.num e X s).run _ J x = 0 := by
  by_cases hp : 0 ≤ s.wt
  · have ha : ¬A.PD := by
      rintro hA
      apply hn
      rw [← h]
      exact hA.add_nonneg (Herm.pad_nonneg_iff.mpr hp)
    rw [Cut.mem_bot.mp ((base_empty X.toWallSys d ha).le (show x ∈ (⊤ : (d.family X A).Cut) from Cut.mem_top)), map_zero]
  · rw [d.num_zero e X hp, Hom.zero_apply]

omit [FaceCutGap] in
lemma candidate_total_of_not (d : Scale) (s : M.Lbl α) (h : A + s.wt.pad e = B)
    (hn : ¬B.PD) :
    (d.candidates e X s h ⊔ (Obj.fst _ _).ker) = ⊤ := by
  apply top_unique
  rintro ⟨x,y⟩ _
  refine Cut.mem_sup.mpr ⟨(x,0), ?_, (0,y), rfl, Prod.ext (add_zero x) (zero_add y)⟩
  refine (d.mem e X h _ _).mpr fun J => ?_
  rw [num_value_zero e X d h hn, map_zero, sub_self]
  exact Cut.zero_mem _

def error (d : Scale) : RawActs.Test M e → ℝ :=
  (d.candidates e X).err (d.ops X) (fun _ r => k.map _ r)

omit [FaceCutGap] [C.Strict] in
lemma normal_err_le (t : RawActs.Test M e)
    (h : ∀ d : Scale, (d.candidates e X).left (d.ops X) (fun _ r => k.map _ r) t ≤
      (d.candidates e X).right (d.ops X) (fun _ r => k.map _ r) t) :
    Normal α (fun d => error e X d t) 0 :=
  Normal.zero fun d => gap_of_le (h d)

theorem normal_err (t : RawActs.Test M e) :
    Normal α (fun d => error e X d t) 0 := by
  have nn : ∀ d, 0 ≤ error e X d t := fun d => RawActs.err_nonneg ..
  rcases t with ⟨A,B,p⟩
  cases p with
  | total s h =>
    by_cases hp : B.PD
    · exact (cokernel_small e X.toWallSys hp s.wt false).smaller nn fun d =>
        (d.presents e X h rfl).gap_total
    · exact normal_err_le e X _ fun d => (candidate_total_of_not e X d s h hp).ge
  | indet s h =>
    exact (kernel_small e X.toWallSys B s.wt false).smaller nn fun d =>
      (d.presents e X h rfl).gap_indet
  | scalar c => exact normal_err_le e X _ fun d => d.scalar_le e X c A (by simp)
  | add _ _ _ h ha hb hc => exact normal_err_le e X _ fun d => d.add_le e X h ha hb hc
  | mul _ _ pa pb hb ha hm => exact normal_err_le e X _ fun d => d.mul_le e X pa pb hb ha hm
  | wall a p h h' ha hb => exact normal_err_le e X _ fun d => d.wall_le e X a p h h' ha hb
  | cover a b hp ha hb h =>
    have pd₁ : A.PD := by
      have hd : (A - a.wt.pad e).PD := by
        rwa [← ha, add_sub_cancel_right, ← hp.wt_eq] at h
      exact hd.mono (sub_le_self _ (Herm.pad_nonneg_iff.mpr hp.2.nonneg))
    have pd₂ : B.PD := ha ▸ pd₁.add_nonneg (Herm.pad_nonneg_iff.mpr hp.2.nonneg)
    have hd := (cokernel_small e X.toWallSys pd₁ a.wt true).add
      (cokernel_small e X.toWallSys pd₂ a.wt false)
    exact (hd.add hd).smaller nn fun d => by
      rw [← two_mul]
      exact d.cover_err e X hp ha hb h

end Candidate
end OAI.NumberTheory.BSD.C06.Diagonal.Scale
