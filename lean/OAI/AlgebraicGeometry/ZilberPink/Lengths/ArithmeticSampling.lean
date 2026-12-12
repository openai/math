module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Specialization
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Arithmetic sampling for reports

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds FourierGates Groups Grid Wire Wire.Register ValuedLattice
open Transport Protocol Nonstandard
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open Filter

lemma staging :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
      ∀ {P : Protocol S} (r : Report P)
        (p : Pattern ((stereo r.n r.R).prod (r.A.prod r.B)) r.Y)
        (q : Pattern r.Y r.Z),
        ∃ m, Staged p q m ∧
          ∃ sl : ★ TestPlan, Standard ☆(sl.N) ∧
            ☆(sl.Fits ⬡(r.R)) ∧ ☆(Ready ⬡(S.k) m.plate sl.plan) := by
  eventually M =>
  intro _ S g P r p q
  obtain ⟨N,std,b⟩ := ‡slim_exists S.k g.k _ _ _ r.R r.small r.smallA r.smallB
    ((congrArg Limited (by transfer; rfl)).mp r.len)
  obtain ⟨m,hm,sl,n,fit,ready⟩ :
      ∃ m, Staged p q m ∧
        ∃ sl : ★ TestPlan, ☆(sl.N) = N ∧
          ☆(sl.Fits ⬡(r.R)) ∧ ☆(Ready ⬡(S.k) m.plate sl.plan) := by
    have hk := g.k.one_lt.le
    transfer [b,hk]
    refine ⟨_,rfl,?_⟩
    obtain ⟨n,a,b,c,d⟩ := b
    exact HodgeEstimate.reserved _ _ _ _ _ _ p q hk N n a b c d
  exact ⟨_,hm,_,n.symm ▸ std,fit,ready⟩

lemma portion :
    ∀ᵂ M, ∀ (A τ : ★ ℝ), 1 ≤ A → Limited A → 0 < st τ →
      ∃ t : ★ unitInterval, 0 < st ☆((t:ℝ)) ∧ ☆((t:ℝ) ≤ 1/2) ∧
        st ☆((t:ℝ)) * st A < st τ := by
  eventually M =>
  intro A τ h hA pos
  have a : 0 < st A := zero_lt_one.trans_le (by simpa using Limited.one.st_mono hA h)
  obtain ⟨r,rpos,lt⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1/2) (div_pos pos a))
  obtain ⟨x,lx,rfl⟩ := exists_st r
  obtain ⟨t,e,le⟩ : ∃ t : ★ unitInterval, ☆((t:ℝ)) = x ∧ ☆((t:ℝ) ≤ 1/2) := by
    have p := pos_of_st_pos rpos
    have l : x < 1/2 := lx.lt_of_st_lt (by simpa using Limited.ratCast (1/2))
      (by simpa using (lt_min_iff.mp lt).1)
    transfer [p,l]
    exact ⟨⟨x,p.le, by linarith⟩,rfl,l.le⟩
  subst x
  exact ⟨t,rpos,le,(lt_div_iff₀ a).mp (lt_min_iff.mp lt).2⟩

lemma hall_agreement :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
      ∀ {P : Protocol S} (r : Report P),
        ∀ᶠ spot in sampleFilter S, ∀ w : P.GridChoice, Matches spot.2 w →
          OnMesh S w.β → r.Agrees w := by
  eventually M =>
  intro _ S g P r
  obtain ⟨p,hp⟩ := r.one.pattern
  obtain ⟨q,hq⟩ := r.two.pattern
  obtain ⟨m,hm,sl,std,fit,ready⟩ := ‡staging g r p q

  obtain ⟨d₀,h⟩ := r.music
  rw [sampleFilter_mem]
  filter_upwards [larger_event S d₀] with d hd

  have prog : JointLengths (prints (d := d) r) m sl P.t.width := by
    refine ⟨temp_pos P,std,ready, fun J τ tol hJ hτ htol => ?_⟩
    obtain ⟨A,hA,lim,pocket⟩ := (h d hd).played sl fit J (limited_of_st_ne_zero hJ.ne')
      (pos_of_st_pos hJ).le
    obtain ⟨t,tpos,tle,spend⟩ := ‡portion A τ hA lim hτ
    obtain ⟨c,bc⟩ := pocket t τ (pos_of_st_pos tpos) (limited_of_st_ne_zero hτ.ne') spend
    refine ⟨t,c,tpos,tle,bc.std, ?_, ‡perform g r hp hq hm htol bc⟩
    have pay : ∀ β : ★ ℝ, S.b₀ ≤ β ∧ β ≤ S.b₁ → ☆(c.Paid β ⬡(S.X)) := bc.paid
    transfer [pay]
    exact pay

  filter_upwards [‡premiere S g d _ _ _ _ _ prog] with H mono
  intro w hw meshPoint i j
  have eq : reading P.t.width (r.z (w,i)) = reading P.t.width (r.z (w,j)) :=
    mono _ meshPoint _ _ ⟨(w,i),hw,rfl,rfl⟩ ⟨(w,j),hw,rfl,rfl⟩
  rw [← reading_recovers (r.z (w,i)) (narrow g r) (temp_pos P),
     ← reading_recovers (r.z (w,j)) (narrow g r) (temp_pos P), eq]

lemma desk_exists :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
      ∀ (P : Protocol S) (spot : LocalSample S),
        ∃ w : P.GridChoice, Matches spot.2 w ∧ OnMesh S w.β := by
  eventually M =>
  rintro _ S g P ⟨d,H⟩
  choose pick hp using (show ∀ i : S.Packet, ∃ p : S.PacketPick i, ☆(p = H.pick i) by
    transfer; exact fun _ => ⟨_,rfl⟩)
  choose thermalData hs using (show ∀ i : S.Packet, ∃ s : GridParameters S, ☆(s = H.thermalData i) by
    transfer; exact fun _ => ⟨_,rfl⟩)
  have := g.finite
  have cnt : (⋃ i, P.bad (thermalData i)).Countable := Set.countable_iUnion fun _ => P.countable _
  obtain ⟨y,hy,gen⟩ := (cnt.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo
    (Set.nonempty_Ioo.mpr g.interval)
  obtain ⟨β,hβ,meshPoint,-,rfl⟩ := ‡beat_onto S g y hy
  exact ⟨⟨pick,thermalData,β,hβ, fun i hi => gen (Set.mem_iUnion.mpr ⟨i,hi⟩)⟩,
    ⟨hp,hs⟩,meshPoint⟩

theorem sampling : Protocol.Sampling := by
  unfold Protocol.Sampling
  eventually M =>
  intro _ S g P
  have := ‡RegisterKit.event
  have := ‡venues_neBot S g
  choose w hw hb using ‡desk_exists g P
  refine ⟨(sampleFilter S).map w,inferInstance, fun r => ?_⟩
  rw [eventually_map]
  filter_upwards [‡hall_agreement g r] with s h
  exact h _ (hw s) (hb s)

end OAI.AlgebraicGeometry.ZilberPink.Lengths
