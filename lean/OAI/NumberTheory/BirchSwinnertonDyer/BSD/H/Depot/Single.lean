module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Depot.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Adelic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Extend

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Depot

open _root_.Filter Filter Topology
open scoped Classical

open Flat

/-! Upgrade a single Proto to sample-compatible TFs over CPlus. -/

variable {P K : Type} [Field K] {F : Type} [Field F] [NumberField F] [Places F]
  {v : FPlace F} {t : Temp}

lemma smallTF : Small.{0} (TF P K) := by
  let code (q : TF P K) (n : ℕ) (f : Format P (Fin n)) (a : Fin n → K) := q.on f a
  refine small_of_injective (f := code) fun q r h => TF.ext fun x => ?_
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin x.I
  let f : Format P (Fin n) :=
    ⟨fun p i j => x.fmt.agrees p (e.symm i) (e.symm j),
      fun p => ⟨fun _ => x.fmt.refl p _,x.fmt.symm,x.fmt.trans⟩,
      fun h => e.symm.injective (x.fmt.sep h), fun s i j => by
        obtain ⟨k,hk⟩ := x.fmt.exists_mix s (e.symm i) (e.symm j)
        exact ⟨e k, by rwa [e.symm_apply_apply]⟩, fun _ _ => x.fmt.finite _ _⟩
  let iso : (Ten.of f (x.val ∘ e.symm)).Iso x := ⟨⟨e.symm,Iff.rfl⟩,fun _ => rfl⟩
  rw [← q.iso iso, ← r.iso iso]
  exact congrFun (congrFun (congrFun h n) f) _

lemma liftable (p : Nat.Primes) : Nonempty (WeakLift (CAlg.incl (p := p))) := by
  obtain ⟨u,r,b,h,d,m,g⟩ := (CPlus.model p).realize
  refine ⟨⟨u,fun x a => ∀ᶠ n in u, CAlg.incl (a n) = r n x, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    choose a ha using (fun n => CAlg.range_incl.mpr (h n x))
    exact ⟨a,Eventually.of_forall ha⟩
  · exact fun x => Eventually.of_forall fun n => (b _ (CAlg.range_incl.mp ⟨x,rfl⟩) n).symm
  · intro x y a c ha hc
    filter_upwards [ha,hc,d x y] with _ i j k using by rw [map_add,k,i,j]
  · intro x y a c ha hc
    filter_upwards [ha,hc,m x y] with _ i j k using by rw [map_mul,k,i,j]
  · exact fun {x a} ha => (g x).congr' (ha.mono fun n e => congrArg norm e.symm)

open Polynomial in
lemma temp_large {L : Type} [NormedField L] [IsAlgClosed L] [IsUltrametricDist L]
    {p : TF P L} {s : ℝ} (hs : 0 < s) (h : p.AtTemp s) : p.Large := by
  obtain ⟨f,d,e⟩ := exists_seq_of_forall_finset_exists (fun x : L => ‖x‖ ≤ 1)
    (fun x y => dist y x = 1) (by
      intro t ht
      rcases t.eq_empty_or_nonempty with rfl|ne
      · exact ⟨0, by simp⟩
      obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero L
        ((∏ x ∈ t, (X - C x)) - C 1) (by
          apply ne_of_gt
          rw [← natDegree_pos_iff_degree_pos,natDegree_sub_C,
            natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
          simpa using ne.card_pos)
      have prod : ∏ x ∈ t, dist y x = 1 := by
        simp only [map_sub,map_prod,aeval_X,aeval_C,Algebra.algebraMap_self_apply,
          sub_eq_zero] at hy
        simpa [dist_eq_norm_sub,←norm_prod] using congrArg norm hy
      have b : ‖y‖ ≤ 1 := by
        by_contra! hn
        have hh x (hx : x ∈ t) : 1 < dist y x := by
          rw [←dist_zero_right] at hn
          exact (lt_max_iff.mp (hn.trans_le (dist_triangle_max y x 0))).resolve_right
            (by simpa using ht x hx)
        exact prod.not_gt ((Finset.prod_const_one).symm.trans_lt
          (Finset.prod_lt_prod_of_nonempty₀ (by simp) hh ne))
      have le x (hx : x ∈ t) : dist y x ≤ 1 :=
        (dist_triangle_max y 0 x).trans (by simpa using And.intro b (ht x hx))
      refine ⟨y,b,fun x hx => (le x hx).antisymm ?_⟩
      rw [← prod, ← Finset.mul_prod_erase _ _ hx]
      exact mul_le_of_le_one_right dist_nonneg (Finset.prod_le_one₀
        (fun _ _ => dist_nonneg) (fun _ hi => le _ (Finset.mem_of_mem_erase hi))))
  refine ⟨f,fun i => (h.nonpos_iff hs).mpr (d i),fun i j hij => ?_⟩
  have one : ‖f i - f j‖ = 1 := by
    rw [← dist_eq_norm_sub]
    rcases lt_or_gt_of_ne hij with l|l
    · rw [dist_comm,e _ _ l]
    exact e _ _ l
  rw [h _ (norm_ne_zero_iff.mp (by rw [one]; exact one_ne_zero)),one]
  simp


variable [MetricSpace P]

def τ (v : FPlace F) (t : Temp) (x : CPlus v.p) : WithBot ℝ :=
  if x = 0 then ⊥ else ↑(Real.log ‖x‖ / t)

lemma Sound.temp {q : TF P (CPlus v.p)} (h : Sound (τ v t) q) :
    q.AtTemp (t:ℝ) :=
  fun x hx => (h.2 x).trans (_root_.ite_eq_right hx)

def Good (g : TF P F) (v : FPlace F) (t : Temp) (q : TF P (CPlus v.p)) : Prop :=
  Sound (τ v t) q ∧ ∀ a : Ten P F, a.BasicAt v →
    q.real (a.mapCoeff (CPlus.embed v)) ≤ g.real a

lemma upgrade {g : TF P F} {p : TF P (CAlg v.p)} (h : Admissible g v t p) :
    ∃ q, Good g v t q ∧ ∀ a : Ten P F,
      q.real (a.mapCoeff (CPlus.embed v)) = p.real (a.mapCoeff (CAlg.embed v)) := by
  obtain ⟨l⟩ := liftable v.p
  obtain ⟨q,eqn,hq⟩ := l.temp p t (by positivity)
    (fun x hx => by rw [CAlg.incl_norm]; exact h.temp x hx)
  have eq (a : Ten P F) :
      q.real (a.mapCoeff (CPlus.embed v)) = p.real (a.mapCoeff (CAlg.embed v)) := by
    rw [← eqn]; rfl
  refine ⟨q,⟨⟨fun x y => ?_,fun x => ?_⟩,fun a ha => ?_⟩,eq⟩
  · rw [← h.realizes, ← eqn, TF.pullCoeff_dist]
  · by_cases hx : x = 0
    · simp [τ,hx]
    · simp [τ,hq x hx,hx]
  · rw [eq]
    by_cases hz : a.NZ
    · rw [← WithBot.coe_le_coe, g.coe_real hz, p.coe_real (by simpa using hz)]
      exact h.le a ha
    rw [g.real_eq_zero hz,p.real_eq_zero (by simpa using hz)]

/-- Joint sample mean for each temperature. -/
structure Pool (g : TF P F) (t : Temp) where
  X : Type
  mean : Mean X
  loc : ∀ v : FPlace F, X → TF P (CPlus v.p)
  good : ∀ v i, Good g v t (loc v i)
  pf : ∀ a : Ten P F, a.NZ → ∀ S, a.GoodOutside S →
    ∑ v ∈ S, wf v * (g.real a - mean (fun i => (loc v i).real (a.mapCoeff (CPlus.embed v)))) ≤
      a.logHeight / t

attribute [local instance] smallTF

abbrev Pack (g : TF P F) (t : Temp) := ∀ v : FPlace F, {q // Good g v t q}

variable {g : TF P F}

def loss (a : Ten P F) (v : FPlace F) (x : Pack g t) :=
  wf v * (g.real a - (x v).val.real (a.mapCoeff (CPlus.embed v)))

def slack (a : Ten P F) (S : Finset (FPlace F)) (x : Pack g t) :=
  a.logHeight / t - ∑ v ∈ S, loss a v x

lemma slack_mul {a b : Ten P F} (ha : a.NZ) (hb : b.NZ) (S) (x : Pack g t) :
    slack (a*b) S x = slack a S x + slack b S x := by
  have h v : loss (a*b) v x = loss a v x + loss b v x := by
    unfold loss
    rw [Ten.mapCoeff_mul,g.real_mul ha hb,
      (x v).val.real_mul (by simpa using ha) (by simpa using hb)]
    ring
  simp only [slack,Ten.logHeight_mul ha hb,h,Finset.sum_add_distrib]
  ring

lemma slack_anti {a : Ten P F} {S T} (hs : a.GoodOutside S) (h : S ⊆ T) (x : Pack g t) :
    slack a T x ≤ slack a S x := by
  unfold slack
  gcongr ?_ - ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg h fun v _ hn => ?_
  exact mul_nonneg (wf_pos _).le (sub_nonneg.mpr ((x _).property.2 _ (hs _ hn)))

variable {dil : ℝ → P → P}

lemma slack_ok (h : Proto dil g) (t : Temp) {a : Ten P F} {S}
    (ha : a.NZ) (hs : a.GoodOutside S) (ε : ℝ) (he : 0 < ε) :
    ∃ x : Pack g t, -ε ≤ slack a S x := by
  obtain ⟨p,hp,ineq⟩ := h.productFormula t a ha S hs ε he
  choose q hq eqn using (fun v => upgrade (hp v))
  refine ⟨fun v => ⟨q v,hq v⟩, ?_⟩
  rw [slack, le_sub_comm, sub_neg_eq_add]
  simpa [loss,eqn] using ineq

lemma pool (h : Proto dil g) (t : Temp) : Nonempty (Pool g t) := by
  have : Nonempty (Pack g t) := by
    obtain ⟨_,hs⟩ := (1 : Ten P F).exists_goodOutside
    exact (slack_ok h t (by simp) hs _ zero_lt_one).nonempty
  let I := {x : Ten P F × Finset (FPlace F) // x.1.NZ ∧ x.1.GoodOutside x.2}
  obtain ⟨m,hm⟩ := positive (fun i : I => (slack i.val.1 i.val.2 : Pack g t → ℝ))
    (fun _ => (Dom.const _).sub (dom_sum _ (fun v => ((Dom.const _).sub
      (dom_sound (fun x : Pack g t => (x v).property.1) _)).smul _)))
    (by
      rintro ⟨⟨a,S⟩,ha,hs⟩ ⟨⟨b,T⟩,hb,ht⟩
      refine ⟨⟨(a*b,S ∪ T),(Ten.mul_nz ..).mpr ⟨ha,hb⟩,
        (hs.mono Finset.subset_union_left).mul (ht.mono Finset.subset_union_right)⟩, fun x => ?_⟩
      rw [slack_mul ha hb]
      exact add_le_add (slack_anti hs Finset.subset_union_left _)
        (slack_anti ht Finset.subset_union_right _))
    (fun i => slack_ok h t i.property.1 i.property.2)
  let e := equivShrink.{0} (Pack g t)
  refine ⟨⟨_,m.map e,fun v i => (e.symm i v).val, fun v i => (e.symm i v).property,
    fun a ha S hs => ?_⟩⟩
  have eq (f) : m.map e f = m (fun x => f (e x)) := rfl
  have h0 := hm ⟨(a,S),ha,hs⟩
  unfold slack loss at h0
  simpa only [m_sub,m_sum,m_mul,Mean.const,sub_nonneg,eq,e.symm_apply_apply] using h0

/-! ## Assembly -/

variable {d : Type} [Fintype d]

attribute [local instance] compactRot

/-- The product formula still holds after frame averaging in a single Pool.
We state it for n large w.r.t. d (as needed). -/
lemma average_pf {n : ℕ} (hn : ∀ x : Frame n, Isometry (place (d:=d) x))
    {g : TF (Big n) F} (hg : g.Realizes) (p : Pool g t)
    (a : Ten (Here d) F) (ha : a.NZ) (S) (hs : a.GoodOutside S) :
    ∑ v ∈ S, wf v * (average n (charge g a) - p.mean (fun i => average n
      (charge (p.loc v i) (a.mapCoeff (CPlus.embed v))))) ≤ a.logHeight / t := by
  let b v := a.mapCoeff (CPlus.embed v)
  let f v x i := charge (p.loc v i) (b v) x
  let F' x := ∑ v ∈ S, wf v * (charge g a x - p.mean (f v x))
  have dom v : Dom (fun x => p.mean (f v x)) :=
    dom_avg _ (dom_sound
      (fun z : Frame n × p.X => (p.good v z.2).1.pull (hn z.1)) (b v))
  have bound : average n F' ≤ a.logHeight / t :=
    (average n).le (dom_sum _ (fun v => ((continuous_dom (charge_cont hg a)).sub
      (dom v)).smul _)) fun x =>
        p.pf (a.push (place x)) ha S hs
  have eq v := m_comm (average n) p.mean (f v) fun x _ he =>
    (charge_equi (b v) x he).mono fun _ h i => (h _ (p.good v i).1.1).le
  unfold F' at bound
  simp only [m_sum,m_mul,m_sub,eq] at bound
  exact bound

structure Family (F : Type) [Field F] [NumberField F] [Places F] where
  g : ∀ n, TF (Big n) F
  proto : ∀ n, Proto Space.dilate (g n)
  p : ∀ n t, Pool (g n) t

namespace Family

variable (R : Family F)

def sampling : Sampling F where
  Ω _ t := ∀ n, (R.p n t).X
  mean _ t := (ultra_mean u (fun n => (R.p n t).mean)).choose

def globalF (d : Type) [Fintype d] : Focus d (LogVal.trivial F) R.g :=
  (Focus.exists_focus d (fun n => ⟨(R.proto n).realizes,
    fun _ => congrArg (fun v : LogVal F => v _) (R.proto n).triv⟩)).some

def localF (d : Type) [Fintype d] (v : FPlace F) (t) (i : ∀ n, (R.p n t).X) :
    Focus d (τ v t) (fun n => (R.p n t).loc v (i n)) :=
  (Focus.exists_focus d (fun n => ((R.p n t).good v (i n)).1)).some

lemma limLoc (v : FPlace F) (t : Temp) (a : Ten (Here d) (CPlus v.p)) :
    Tendsto (fun n => (R.p n t).mean (fun i => average n (charge ((R.p n t).loc v i) a)))
      u (𝓝 (R.sampling.mean v t (fun i => (R.localF d v t i).p.real a))) := by
  obtain ⟨C,hc⟩ := cap (τ v t) a
  exact (ultra_mean u (fun n => (R.p n t).mean)).choose_spec _ _
    (fun i => (R.localF d v t i).lim a)
    ⟨C,(eventual_iso d).mono fun n hn i => (average n).abs_le_of fun x =>
      hc _ (((R.p n t).good v i).1.pull (hn x))⟩

lemma real_le (v : FPlace F) (t) (i : ∀ n, (R.p n t).X)
    (a : Ten (Here d) F) (ha : a.BasicAt v) :
    (R.localF d v t i).p.real (a.mapCoeff (CPlus.embed v)) ≤ (R.globalF d).p.real a := by
  refine le_of_tendsto_of_tendsto' ((R.localF d v t i).lim _) ((R.globalF d).lim a)
    fun n => ?_
  have h := (R.p n t).good v (i n)
  exact (average n).mono (continuous_dom (charge_cont h.1.1 _))
    (continuous_dom (charge_cont (R.proto n).realizes a))
    (fun x => h.2 (a.push (place x)) ha)

def atlas (d : Type) [Fintype d] : AdelicAtlas R.sampling d where
  geo := (R.globalF d).p
  loc v t i := (R.localF d v t i).p
  geo_realizes := (R.globalF d).dst.1
  geo_triv := LogVal.ext (R.globalF d).dst.2
  geo_large := TF.large_of_triv (LogVal.ext (R.globalF d).dst.2)
  geo_homogeneous := (R.globalF d).homogeneous (fun n => (R.proto n).homog)
  geo_invariant := (R.globalF d).inv
  loc_realizes v t i := (R.localF d v t i).dst.1
  loc_temp v t i := (R.localF d v t i).dst.temp
  loc_large v t i := temp_large (by positivity) (R.localF d v t i).dst.temp
  loc_invariant v t i := (R.localF d v t i).inv
  loc_dom v t := dom_sound (fun i => (R.localF d v t i).dst)
  loc_le v t i a ha := by
    by_cases h : a.NZ
    · rw [← (R.globalF d).p.coe_real h, ← (R.localF d v t i).p.coe_real (by simpa using h),
        WithBot.coe_le_coe]
      exact R.real_le v t i a ha
    · simp [((R.localF d v t i).p.eq_bot_iff _).mpr (show ¬(a.mapCoeff (CPlus.embed v)).NZ by
        simpa using h)]
  formula t a ha S hS := by
    exact le_of_tendsto (tendsto_finsetSum S (fun v _ =>
      (((R.globalF d).lim a).sub (R.limLoc v t (a.mapCoeff (CPlus.embed v)))).const_mul (wf v)))
      ((eventual_iso d).mono fun n hn => average_pf hn (R.proto n).realizes (R.p n t) a ha S hS)

def supply : Supply F where
  toSampling := R.sampling
  toAdelicAtlas := R.atlas _
  extensions d _ := ⟨R.atlas d,
    (R.globalF d).agree (R.globalF _),
    fun v t i => (R.localF d v t i).agree (R.localF _ v t i)⟩

end Family

theorem result (h : ProtoExists F) : Nonempty (Supply F) := by
  choose g hg using h
  exact ⟨Family.supply ⟨g,hg,fun n t => (pool (hg n) t).some⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Depot
