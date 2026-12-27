module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Passage.Column

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

namespace Passage

structure Row (p : Nat.Primes) (R D E X Y A : Type) [CommRing R]
    [NormedAddCommGroup D] [Module R D]
    [NormedAddCommGroup E] [Module R E]
    [NormedAddCommGroup X] [Module R X]
    [NormedAddCommGroup Y] [Module R Y]
    [NormedAddCommGroup A] [Module R A] where
  l : Line p R D X
  r : Line p R E Y
  ρ : Representation R (Gp p) A
  cont : Continuous (fun x : Gp p × A => ρ x.1 x.2)
  u : D →ₗ[R] E
  i : A →L[R] X
  g : X →L[R] Y
  s : Y →L[R] X
  igal (k x) : i (ρ k x) = l.A.a k (i x)
  ggal (k x) : g (l.A.a k x) = r.A.a k (g x)
  iu (x) : g (l.i x) = r.i (u x)
  norm (x) : ‖i x‖ = ‖x‖
  contract (x) : ‖g x‖ ≤ ‖x‖
  ex (x) : g x = 0 ↔ ∃ a, i a = x
  gs (x) : g (s x) = x
  onto (η : ℝ) (hη : 1 < η) (x) : ∃ y, g y = x ∧ ‖y‖ ≤ η * ‖x‖

variable {R D E X Y A : Type} [CommRing R]
  [NormedAddCommGroup D] [Module R D]
  [NormedAddCommGroup E] [Module R E]
  [NormedAddCommGroup X] [Module R X]
  [NormedAddCommGroup Y] [Module R Y]
  [NormedAddCommGroup A] [Module R A]

namespace Row

variable (F : Row p R D E X Y A)

lemma iso : Isometry F.i := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,F.norm]

lemma contract_u (x) : ‖F.u x‖ ≤ ‖x‖ := by
  rw [← F.r.norm,← F.iu]
  exact (F.contract _).trans_eq (F.l.norm x)

variable [ContinuousConstSMul R X]
  [ContinuousConstSMul R Y]
  [ContinuousConstSMul R A]

abbrev rep : CRep R (Gp p) where
  V := A
  ρ := F.ρ
  cont := F.cont

abbrev T := F.rep.liveTrio

def inc : CRep.SHom (RingHom.id R) F.rep F.l.rep where
  hom := F.i.toLinearMap
  comm := F.igal
  cont := F.i.continuous

def gap : CRep.SHom (RingHom.id R) F.l.rep F.r.rep where
  hom := F.g.toLinearMap
  comm := F.ggal
  cont := F.g.continuous

def sec (n : ℕ) : F.r.rep.Cochain n →ₗ[R] F.l.rep.Cochain n where
  toFun x := ⟨fun k => F.s (x k), F.s.continuous.comp x.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun _ => map_add F.s _ _
  map_smul' _ _ := ContinuousMap.ext fun _ => map_smul F.s _ _

private lemma cap_map {Z U V : Type} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    (x : C(Z,U)) (y : C(Z,V)) (h : ∀ k, ‖x k‖ ≤ ‖y k‖) :
    ‖x‖ ≤ ‖y‖ :=
  (x.norm_le (norm_nonneg _)).mpr fun k => (h k).trans (y.norm_coe_le_norm k)

private lemma cap_same {Z U V : Type} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    (x : C(Z,U)) (y : C(Z,V)) (h : ∀ k, ‖x k‖ = ‖y k‖) :
    ‖x‖ = ‖y‖ :=
  (cap_map x y (fun k => (h k).le)).antisymm (cap_map y x (fun k => (h k).ge))

omit [ContinuousConstSMul R Y] in
lemma norm_inc (n : ℕ) (x) : ‖F.inc.cw n x‖ = ‖x‖ := cap_same _ _ fun _ => F.norm _

omit [ContinuousConstSMul R Y] in
lemma inj_inc (n : ℕ) : Function.Injective (F.inc.cw n) := by
  intro x y h
  exact ContinuousMap.ext fun k => F.iso.injective (DFunLike.congr_fun h k)

lemma exact_inc (n : ℕ) (x) :
    F.gap.cw n x = 0 ↔ ∃ a, F.inc.cw n a = x := by
  constructor
  · intro h
    choose a ha using fun k => (F.ex (x k)).mp (DFunLike.congr_fun h k)
    have : Continuous a := F.iso.isEmbedding.continuous_iff.mpr (by
      simp only [Function.comp_def,ha]; exact x.continuous)
    exact ⟨⟨a,this⟩, ContinuousMap.ext ha⟩
  · rintro ⟨a,rfl⟩
    exact ContinuousMap.ext fun k => (F.ex _).mpr ⟨a k,rfl⟩

lemma exact2 (x) :
    F.gap.live.f2 x = 0 ↔ ∃ a, F.inc.live.f2 a = x := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (F.exact_inc 2 x.val).mp (congrArg Subtype.val h)
    have e : F.rep.d 2 a = 0 :=
      F.inj_inc _ (by rw [← CRep.SHom.d_cw,map_zero,ha]; exact x.property)
    exact ⟨⟨a,e⟩,Subtype.ext ha⟩
  · rintro ⟨a,rfl⟩
    exact Subtype.ext ((F.exact_inc 2 _).mpr ⟨a.val,rfl⟩)

variable [IsUltrametricDist X] [CompleteSpace X] [NormedSpace ℚ_[p] X]
  [IsUltrametricDist Y] [CompleteSpace Y] [NormedSpace ℚ_[p] Y]

def ladder : Ladder F.T F.l.T F.r.T D E where
  l := F.l.column
  r := F.r.column
  u := F.u
  i := F.inc.live
  g := F.gap.live
  s := F.sec 0
  t := F.sec 1
  gj := fun _ => F.l.map_j _ F.gap (F.iu _)
  gk := fun _ => F.l.map_k _ F.gap (F.iu _)
  inj0 := F.inj_inc _
  inj1 := F.inj_inc _
  inj2 _ _ h := Subtype.ext (F.inj_inc 2 (congrArg Subtype.val h))
  ex0 := F.exact_inc _
  ex1 := F.exact_inc _
  ex2 := F.exact2
  gs _ := ContinuousMap.ext fun _ => F.gs _
  gt _ := ContinuousMap.ext fun _ => F.gs _

lemma norm_i1 (x) : ‖F.ladder.i.f1 x‖ = ‖x‖ := F.norm_inc 1 x
lemma norm_i2 (x) : ‖F.ladder.i.f2 x‖ = ‖x‖ := F.norm_inc 2 x.val

lemma bound_g1 (x) : ‖F.ladder.g.f1 x‖ ≤ ‖x‖ := cap_map _ _ fun _ => F.contract _

lemma lift_g0 (η : ℝ) (hη : 1 < η) (x) :
    ∃ y, F.ladder.g.f0 y = x ∧ ‖y‖ ≤ η * ‖x‖ := by
  obtain ⟨y,e,h⟩ := F.onto η hη (x Fin.elim0)
  refine ⟨F.l.base y, ContinuousMap.ext fun k =>
    e.trans (congrArg x (Subsingleton.elim Fin.elim0 k)), ?_⟩
  rw [Line.norm_base]
  exact h.trans (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) (zero_lt_one.trans hη).le)

omit [ContinuousConstSMul R X] [IsUltrametricDist X] [CompleteSpace X] [NormedSpace ℚ_[p] X] in
lemma bound_zero
    (f : CRep.SHom (RingHom.id R) F.rep F.r.rep) (nf : ∀ x, ‖f x‖ = ‖x‖)
    (hr : F.r.A.Tight) (η : ℝ) (hη : 1 < η)
    (hb : ∀ x, ‖x‖ ≤ η * ‖F.r.v x‖) (x) :
    ‖x‖ ≤ η^2 * ‖F.T.d0 x‖ := by
  have h := F.r.lower hr _ _ hη hη.le hb (f.live.f0 x)
  have n : ‖f.live.f0 x‖ = ‖x‖ := cap_same _ _ fun _ => nf _
  have n' (y) : ‖f.live.f1 y‖ = ‖y‖ := cap_same _ _ fun _ => nf _
  rw [n,f.live.comm0,n',← mul_assoc,← pow_two] at h
  exact h

lemma bound_one (hl : F.l.A.Tight) (hr : F.r.A.Tight)
    (η : ℝ) (hη : 1 < η) (hv : Function.Surjective F.r.v)
    (hb : ∀ x, ‖x‖ ≤ η * ‖F.r.v x‖) (y) :
    ∃ x, F.T.d1 x = y ∧ ‖x‖ ≤ η^2 * ‖y‖ := by
  let c := Real.sqrt η
  let s := Real.sqrt c
  have hc : 1 < c := (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hη)
  have hs : 1 < s := (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hc)
  obtain ⟨b,eb,nb⟩ := F.l.top_bound (F.ladder.i.f2 y) c hc
  specialize nb hl
  rw [F.norm_i2] at nb
  have h : F.r.T.d1 (F.ladder.g.f1 b) = 0 := by rw [Trio.Map.comm1,eb,F.ladder.gi2]
  obtain ⟨z,ez⟩ := F.r.onto hv h
  have nz := F.r.lower hr s η hs hη.le hb z
  rw [ez] at nz
  obtain ⟨a,ea,na⟩ := F.lift_g0 s hs z
  obtain ⟨x,ex,hx⟩ := F.ladder.sur_chase eb (x:=a) (by rw [ea,ez])
  refine ⟨x,ex,?_⟩
  rw [← F.norm_i1 x,hx]
  have hsp := (zero_lt_one.trans hs).le
  have hp := (zero_lt_one.trans hη).le
  have hs₂ : s*s = c := Real.mul_self_sqrt (zero_lt_one.trans hc).le
  have hc₂ : c*c = η := Real.mul_self_sqrt hp
  refine cap_sub (x:=b) ?_ ((F.l.norm_d0 hl a).trans ?_)
  · have he : c ≤ η := (le_mul_of_one_le_left (zero_lt_one.trans hc).le hc.le).trans_eq hc₂
    exact nb.trans (mul_le_mul_of_nonneg_right (he.trans (by
      rw [pow_two]; exact le_mul_of_one_le_left hp hη.le)) (norm_nonneg _))
  · calc
      _ ≤ s * (η * (s * (c * ‖y‖))) := na.trans (mul_le_mul_of_nonneg_left
        (nz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((F.bound_g1 _).trans nb) hsp) hp)) hsp)
      _ = _ := by
        rw [mul_left_comm,← mul_assoc s,hs₂,← mul_assoc c,hc₂,← mul_assoc,pow_two]

lemma bound_out (hl : F.l.A.Tight) (η : ℝ) (hη : 1 < η) (x : F.T.Z) :
    ∃ y : F.ladder.total.Z,
      F.ladder.cmp.h1 (F.ladder.total.q1 y) = F.T.q1 x ∧ ‖y.val.1‖ ≤ η^2 * ‖x‖ := by
  obtain ⟨a,b,e,-,h⟩ := F.l.cover_bound (x:=F.ladder.i.f1 x) (F.ladder.i.z x).property
    (η^2) (one_lt_pow₀ hη (by decide))
  obtain ⟨y,hy,ey⟩ := F.ladder.cmp_out x e
  specialize h hl
  rw [F.norm_i1] at h
  exact ⟨y,ey,by rw [hy]; exact h⟩

lemma bound_in (hl : F.l.A.Tight)
    (η : ℝ) (hη : 1 < η) (hv : Function.Surjective F.r.v)
    (hb : ∀ x, ‖x‖ ≤ η * ‖F.r.v x‖) (a : D) :
    ∃ (x : F.T.Z) (y : F.ladder.total.Z), y.val.1 = a ∧
      F.ladder.cmp.h1 (F.ladder.total.q1 y) = F.T.q1 x ∧ ‖x‖ ≤ η^2 * ‖a‖ := by
  obtain ⟨z,ez⟩ := hv (F.u a)
  let y : F.ladder.total.Z := ⟨(a,z), sub_eq_zero.mpr ez.symm⟩
  obtain ⟨b,eb,nb⟩ := F.lift_g0 η hη (F.r.j z)
  obtain ⟨x,hx,ex⟩ := F.ladder.cmp_in y eb
  refine ⟨x,y,rfl,ex,?_⟩
  change ‖x.val‖ ≤ _
  rw [← F.norm_i1,hx]
  have hp := (zero_lt_one.trans hη).le
  refine cap_sub (x:=F.l.k a) ?_ ((F.l.norm_d0 hl b).trans ?_)
  · rw [F.l.norm_k hl]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hη.le)
  · specialize hb z
    rw [ez] at hb
    rw [F.r.norm_j] at nb
    rw [pow_two,mul_assoc]
    exact nb.trans (mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left (F.contract_u a) hp)) hp)

lemma readout (x : F.ladder.total.Z) (y : F.T.Z) :
    F.ladder.cmp.h1 (F.ladder.total.q1 x) = F.T.q1 y ↔
      ∃ b, F.g b = F.r.i x.val.2 ∧
        (∀ k ∈ H' p, F.i (y.val (fun _ => k)) + (F.l.A.a k b - b) = 0) ∧
        F.i (y.val (fun _ => gamma p)) + (F.l.A.a (gamma p) b - b) = F.l.i x.val.1 := by
  constructor
  · rw [Trio.Map.h1_q1,F.T.q1_eq]
    rintro ⟨a,ha⟩
    let c := F.ladder.s (F.ladder.r.j x.val.2) + F.ladder.i.f0 a
    have g : F.ladder.g.f0 c = F.ladder.r.j x.val.2 := by
      unfold c; rw [map_add,F.ladder.gs,F.ladder.gi0,add_zero]
    have e : F.ladder.i.f1 y + F.l.T.d0 c = F.ladder.l.k x.val.1 := by
      unfold c
      rw [map_add,F.ladder.i.comm0,ha,map_sub,F.ladder.cmp_z]
      abel
    let b := c Fin.elim0
    have hi := F.l.infl x.val.1
    have h (k) : F.i (y.val (fun _ => k)) + (F.l.A.a k b - b)
        = F.l.inflate x.val.1 k := by
      have w := DFunLike.congr_fun e (fun _ => k)
      rw [ContinuousMap.add_apply,Line.d0] at w
      exact w
    exact ⟨b,DFunLike.congr_fun g Fin.elim0, fun k hk => (h k).trans (hi.low k hk),
      (h _).trans hi.val⟩
  · rintro ⟨b,g,lo,hi⟩
    let c := F.l.base b
    refine F.ladder.cmp_class x y (b:=c) ?_ (ContinuousMap.ext fun _ => g)
    rw [eq_sub_iff_add_eq]
    let z := F.ladder.i.f1 y + F.l.T.d0 c
    have hz : F.l.T.d1 z = 0 := by
      unfold z
      rw [map_add,F.ladder.i.comm1,show F.T.d1 y = 0 from y.property,map_zero,F.l.T.sq,add_zero]
    let f : C(Gp p,X) := ⟨fun k => z fun _ => k, z.continuous.comp (by fun_prop)⟩
    have eq (k) : f k = F.i (y.val (fun _ => k)) + (F.l.A.a k b - b) := by
      change F.i _ + F.l.T.d0 c _ = _
      rw [Line.d0]; rfl
    have inf : F.l.A.Infl (F.l.i x.val.1) f := by
      refine ⟨?_,fun k hk => (eq k).trans (lo k hk), (eq _).trans hi⟩
      intro k h
      have w := F.l.d1 z ![k,h]
      rw [hz] at w
      replace w : (0:X) = F.l.A.a k (f h) - f (k*h) + f k := w
      linear_combination (norm := abel) w
    have ef := inf.unique (F.l.infl _)
    exact ContinuousMap.ext fun k =>
      (congrArg z (funext fun i => congrArg k (Subsingleton.elim i 0))).trans
        (DFunLike.congr_fun ef (k 0))

variable {S D' E' X' Y' A' : Type} [CommRing S]
  [NormedAddCommGroup D'] [Module S D']
  [NormedAddCommGroup E'] [Module S E']
  [NormedAddCommGroup X'] [Module S X']
  [NormedAddCommGroup Y'] [Module S Y']
  [NormedAddCommGroup A'] [Module S A']
  [ContinuousConstSMul S X']
  [ContinuousConstSMul S Y']
  [ContinuousConstSMul S A']
  [IsUltrametricDist X'] [CompleteSpace X'] [NormedSpace ℚ_[p] X']
  [IsUltrametricDist Y'] [CompleteSpace Y'] [NormedSpace ℚ_[p] Y']
  (F' : Row p S D' E' X' Y' A') {σ : R →+* S}

lemma natural (α : CRep.SHom σ F.rep F'.rep)
    (β : Trio.Map σ F.ladder.total F'.ladder.total)
    (m : CRep.SHom σ F.l.rep F'.l.rep)
    (n : CRep.SHom σ F.r.rep F'.r.rep)
    (hi : ∀ x, m (F.i x) = F'.i (α x))
    (hl : ∀ x, m (F.l.i x) = F'.l.i (β.f0 x))
    (hr : ∀ x, n (F.r.i x) = F'.r.i (β.f2 x))
    (hs : ∀ x, m (F.s x) = F'.s (n x))
    (mid : ∀ x, β.f1 x = (β.f0 x.1, β.f2 x.2)) :
    α.live.comp F.ladder.cmp = F'.ladder.cmp.comp β :=
  F.ladder.natural _ α.live β m.live n.live
    (fun x => ContinuousMap.ext fun k => hi (x k))
    (fun x => ContinuousMap.ext fun k => hi (x k))
    (fun x => Subtype.ext (ContinuousMap.ext fun k => hi (x.val k)))
    (fun x => F.l.map_j _ _ (hl x))
    (fun x => F.l.map_k _ _ (hl x))
    (fun x => F.r.map_j _ _ (hr x))
    (fun x => F.r.map_k _ _ (hr x))
    (fun x => ContinuousMap.ext fun k => hs (x k))
    (fun x => ContinuousMap.ext fun k => hs (x k))
    mid

end Row
end Passage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
