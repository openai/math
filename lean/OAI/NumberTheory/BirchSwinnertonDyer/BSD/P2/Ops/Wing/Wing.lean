module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Bend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Wing

open Filter Set SharedCat Topology

@[expose] public def Line (t : Bend → ℝ) : Prop :=
  ∃ A u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ ∀ J, t J = A + J.a*u + J.b*v

def span (J : Bend) (z : ℝ) : Prop := J.a ≤ z ∧ J.b ≤ 1-z

def wing : Bool → ℝ → ℝ
  | false, z => z
  | true, z => 1-z

lemma left (J : Bend) :
    span J J.a ∧ (J.a : ℝ) ∈ Icc 0 1 := by
  have hs : (J.a:ℝ)+J.b ≤ 1 := by exact_mod_cast J.small.le
  exact ⟨⟨le_rfl, le_sub_iff_add_le'.mpr hs⟩, Rat.cast_nonneg.mpr J.a_nonneg,
    (le_add_of_nonneg_right (Rat.cast_nonneg.mpr J.b_nonneg)).trans hs⟩

variable {η : ℝ}

lemma tilt {A u v : ℝ} (h : 0 < η) :
    ∃ b c, ∃ d : ℝ, 0 < d ∧ ∀ z ∈ Icc (0:ℝ) 1,
      (A + z*u + (1-z)*v) - (c + wing b z*d) ∈ Icc (η/2) (3*η/4) := by
  rcases le_total v u with g|g
  · refine ⟨false,A+v-3*η/4,u-v+η/4,by linarith,?_⟩
    rintro z ⟨hz,hw⟩
    rw [wing]
    have := mul_nonneg (sub_nonneg.mpr hw) h.le
    constructor <;> linarith [mul_nonneg hz h.le]
  · refine ⟨true,A+u-3*η/4,v-u+η/4,by linarith,?_⟩
    rintro z ⟨hz,hw⟩
    rw [wing]
    have := mul_nonneg (sub_nonneg.mpr hw) h.le
    constructor <;> linarith [mul_nonneg hz h.le]

lemma sandwich {t : Bend → ℝ} (ht : Line t) (h : 0 < η) :
    ∃ b c, ∃ d : ℝ, 0 < d ∧
      (∀ᶠ n in atTop, ∀ j : Fin n, c + wing b (Bend.uniform j).a*d ≤ t (Bend.uniform j)) ∧
      (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ J z, z ∈ Icc (0:ℝ) 1 → span J z →
        t J - η ≤ c + (wing b z - δ)*d) := by
  obtain ⟨A,u,v,hu,hv,g⟩ := ht
  obtain ⟨b,c,d,hd,hcd⟩ := tilt (A:=A) (u:=u) (v:=v) h
  refine ⟨b,c,d,hd,?_,?_⟩
  · filter_upwards [tendsto_const_div_atTop_nhds_zero_nat v
      (gt_mem_nhds (half_pos h))] with n hn j
    have : (1 - ((Bend.uniform j).a:ℝ) - (Bend.uniform j).b) * v < η/2 := by
      have := congrArg (fun q : ℚ => (q:ℝ)) (Bend.uniform_gap j)
      rw [Bend.gap] at this
      push_cast at this
      rwa [this, div_mul_eq_mul_div, one_mul]
    rw [g]
    linarith [(hcd _ (left (Bend.uniform j)).2).1]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < η/4/d by positivity))] with δ hδ J z hz hj
    rw [g]
    linarith [(lt_div_iff₀ hd).mp hδ, (hcd z hz).2,
      mul_le_mul_of_nonneg_right hj.1 hu, mul_le_mul_of_nonneg_right hj.2 hv]

universe w
variable {L : Type*} [CompleteLattice L] [Score.HasGap L] {α ι : Type*}

def bank (e : Term α) (c d : ℝ) := (e.shift (-c)).scale d⁻¹

lemma bank_level (v : α → Score L) (e c) {d} (hd : 0 < d) (z) :
    ((bank e c d).eval v).level z = (e.eval v).level (c + z*d) := by
  rw [bank, Term.eval, Term.eval, Score.level_scale _ (inv_pos.mpr hd),
    Score.level_shift, sub_neg_eq_add, div_inv_eq_mul, add_comm]

variable (f : ι → Term α) (t : ι → Bend → ℝ) (g : ∀ i, Line (t i)) (v : α → Score L)

include g in
lemma build (h : 0 < η) (s : Finset ι) :
    ∃ e : Bool → Term α, (∀ b, (e b).eval v ≤ Score.const 1) ∧
    (∀ᶠ n in atTop, ∀ (M : Type w) [CompleteLattice M] [Score.HasGap M]
      (w : α → Score M) (j : Fin n) b,
      s.inf (fun i => ((f i).eval w).level (t i (Bend.uniform j))) ≤
        ((e b).eval w).level (wing b (Bend.uniform j).a)) ∧
    (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i ∈ s, ∀ J z, z ∈ Icc (0:ℝ) 1 → span J z →
      ∃ b, ((e b).eval v).level (wing b z - δ) ≤ ((f i).eval v).level (t i J - η)) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨fun _ => .const 1, fun _ => le_rfl, Eventually.of_forall ?_, by simp⟩
    intro n M _ _ w j b
    rw [Term.eval, Score.level_const, _root_.ite_eq_left]
    · exact le_top
    · cases b
      · exact (left _).2.2
      · exact sub_le_self _ (left _).2.1
  | cons i s _ ih =>
    obtain ⟨e,u,p,q⟩ := ih
    obtain ⟨b,c,d,hd,a,k⟩ := sandwich (g i) h
    refine ⟨fun z => if z = b then (e z).inf (bank (f i) c d) else e z, ?_, ?_, ?_⟩
    · intro z
      beta_reduce
      split
      · exact inf_le_left.trans (u z)
      · exact u z
    · filter_upwards [p,a] with n pn an M _ _ w j z
      rw [Finset.inf_cons]
      split
      · subst z
        rw [Term.eval, Score.level_inf, bank_level _ _ _ hd]
        exact le_inf (inf_le_right.trans (pn M w j b))
          (inf_le_left.trans (Score.antitone _ (an j)))
      · exact inf_le_right.trans (pn M w j z)
    · filter_upwards [q,k] with δ qd kd j hj J z hz hjz
      rcases Finset.mem_cons.mp hj with rfl | hj
      · use b
        rw [_root_.ite_eq_left rfl, Term.eval, Score.level_inf, bank_level _ _ _ hd]
        exact inf_le_right.trans (Score.antitone _ (kd J z hz hjz))
      obtain ⟨b',hb⟩ := qd j hj J z hz hjz
      refine ⟨b', ?_⟩
      split
      · rw [Term.eval, Score.level_inf]
        exact inf_le_left.trans hb
      · exact hb

lemma decode {f g : Score L} (hf : f ≤ Score.const 1) (hg : g ≤ Score.const 1)
    {δ} (hδ : 0 < δ) {y : L}
    (h : ∀ z ∈ Icc (0:ℝ) 1, f.level (z - δ) ⊓ g.level (1-z-δ) ≤ y) :
    (f+g).level 1 ≤ y := by
  refine (Score.level_le_strict _ (sub_lt_self _ hδ)).trans (Score.strict_add_le_iff.mpr ?_)
  intro a b hab
  by_cases ha : a ≤ 1; swap
  · apply inf_le_left.trans ((hf _).trans _)
    simp [ha]
  by_cases hb : b ≤ 1; swap
  · apply inf_le_right.trans ((hg _).trans _)
    simp [hb]
  refine (inf_le_inf (f.antitone ?_) (g.antitone ?_)).trans
    (h (max a 0) ⟨le_max_right .., max_le ha zero_le_one⟩)
  · rw [sub_le_iff_le_add, max_le_iff]; constructor <;> linarith
  · linarith [le_max_left a 0]

variable (x : L)
variable (carry : ∀ {n : ℕ}, 0 < n → ∀ (s : Finset ι) (e : Term α),
    (∀ (M : Type w) [CompleteLattice M] [Score.HasGap M] (w : α → Score M) (j : Fin n),
      s.inf (fun i => ((f i).eval w).level (t i (Bend.uniform j))) ≤ (e.eval w).level 1) →
    x ≤ (e.eval v).level 1)
include g carry

variable {m : ℕ} {S : Fin m → Bend}

lemma finite (hc : ClosedCover S) (s : Finset ι) (hη : 0 < η) :
    x ≤ Finset.univ.sup (fun j => s.inf (fun i => ((f i).eval v).level (t i (S j) - η))) := by
  obtain ⟨e,u,p,q⟩ := build.{w} f t g v hη s
  obtain ⟨n,pn,hn⟩ := (p.and (eventually_gt_atTop 0)).exists
  obtain ⟨δ,qd,hd⟩ := (q.and self_mem_nhdsWithin).exists
  refine (carry hn s ((e false).add (e true)) ?_).trans ?_
  · intro M _ _ w j
    rw [Term.eval]
    refine (le_inf (pn M w j false) (pn M w j true)).trans (Score.inf_le_level_add ?_)
    simp [wing]
  · rw [Term.eval]
    refine decode (u false) (u true) hd ?_
    intro z hz
    obtain ⟨j,hj⟩ := hc z hz
    apply Finset.le_sup_of_le (Finset.mem_univ j)
    refine Finset.le_inf fun i hi => ?_
    obtain ⟨b,hb⟩ := qd i hi _ _ hz hj
    cases b
    · exact inf_le_left.trans hb
    · exact inf_le_right.trans hb

/-- The envelope argument. For the transport hypothesis `carry`: given
a uniform mesh and finitely many tests, suppose the tests at each of these
mesh intervals imply a certain expression level, universally in a
second model (one may apply this in any of the ordinary models). Such
a level is to hold on the input `x`. -/
public lemma cover (hc : ClosedCover S) :
    x ≤ Finset.univ.sup (fun j => ⨅ i, ((f i).eval v).level (t i (S j))) := by
  obtain ⟨_,_,_⟩ := Score.gap L
  refine ge_of_tendsto (Tendsto.finset_sup_nhds_apply
    (fun _ _ => tendsto_finset_inf _)) (Eventually.of_forall fun s => ?_)
  have ht (a : ℝ) : Tendsto (fun η => a - η) (𝓝[>] 0) (𝓝[<] a) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (tendsto_const_nhds (x := a)).sub (tendsto_id (x := 𝓝 (0:ℝ)))
    · exact eventually_nhdsWithin_of_forall (fun _ h => sub_lt_self a h)
  refine ge_of_tendsto (Tendsto.finset_sup_nhds_apply
    (fun _ _ => Tendsto.finset_inf_nhds_apply
      (fun i _ => (((f i).eval v).tendsto_level_left _).comp (ht _)))) ?_
  exact eventually_nhdsWithin_of_forall (fun _ => finite f t g v x carry hc s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Wing
