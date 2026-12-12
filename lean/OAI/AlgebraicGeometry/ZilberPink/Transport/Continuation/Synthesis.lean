module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.GridTests
import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.UniformRates
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index
import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Distance

/-!
TransportSynthesis via GridTimeBounds synthesis and GridTest.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

open Nonstandard Protocol GridEstimates

@[local fun_prop] private lemma factorial : Budgeted Nat.factorial :=
  (show Budgeted (fun n : ℕ => n ^ n) from by fun_prop).nat_le Nat.factorial_le_pow

private lemma shines :
    ∀ᵂ M, ∀ {S : Scale}, S.Good →
    ∀ {c d N : ★ ℕ}, Standard c → Standard d → Standard N →
    ∀ {n : Ix}, Standard n.card →
    ∀ {R : ★ Region} {w : horn n R} {β : ★ ℝ},
      ☆(UniformSlices N c d (GridEstimates.pitch ⬡(S.k) ⬡(S.C) β) w) → BoundedSlices w S.k := by
  have f : Budgeted (fun p : ℕ × ℕ => rangeBound p.1 p.2) := by unfold rangeBound; fun_prop
  eventually M =>
  intro S g c d N hc hd hN n hn R w β h x
  let P := ☆(glass ⟨n,R⟩ d)
  have hP : Standard P := by
    refine (congrArg Standard ?_).mp (‡(Budgeted.binary f) _ _ hn hd)
    transfer +zeta; rfl
  obtain ⟨B,r,t,e⟩ : ∃ B : ★ Exterior.BlaschkeData,
      cnorm ☆B.cp = (sExp (S.C*S.k))⁻¹ ∧
      0 ≤ ☆B.dark / S.k ∧
      ☆B.dark / S.k ≤ ((N:★ ℝ)+1)*(2*S.C) ∧
      ☆(Nonempty (TensorBand.SliceFrame w B x ⬡(6*c) P)) := by
    transfer +zeta [h,g.k.pos]
    obtain ⟨B,r,t,e⟩ := h x
    refine ⟨B,r.trans (exp_neg _),div_nonneg B.dark_nonneg (by positivity),?_,e⟩
    rw [div_le_iff₀ (by positivity)]
    simpa [GridEstimates.pitch,mul_assoc] using t

  exact ⟨B,_,_,(standard_ofNat 6).mul hc,hP,r ▸
    (g.k.of_le (le_mul_of_one_le_left g.k.nonneg g.C_one)).exp.inv,
    ((hN.limited.add .one).mul ((Limited.ofNat 2).mul g.C)).of_le t e.1,e.2⟩

private lemma palette :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
      ∀ {P : Protocol S} {W : P.Lineup}, Timed W →
      ∀ {n : Ix} (R : ★ Region) {c d N : ★ ℕ} {O : ★ VariationTuple} {V : ★(TensorPresentation O n.α)},
        Standard n.card → Standard c → Standard d → Standard N → ☆(V.CenteredVariation d) →
        ∃ (D e η : ★ ℝ), Limited D ∧ Tiny (e/η) ∧ Tiny η ∧ 0 < η ∧ Huge (η*S.ρ) ∧
          ∀ s, ☆(GridTimeBounds (L := ⟨n,R⟩) V ⬡(W s) c ⬡(S.C) D e N) := by
  eventually M =>
  intro _ S g P W i n R c d N O V hn hc hd hN br
  obtain ⟨B,b⟩ : ∃ (B : ★(OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing n.α)), ☆(B = V.B) := by transfer; exact ⟨_,rfl⟩
  obtain ⟨e,η,t,pos,h,u,_,spr⟩ := ‡wind g i n hn R B
    (hd.of_le (by transfer [br,b]; rw [b]; exact br.width)) N hN
  let r := (n.card:★ ℝ) * (200 * P.t.width * 1)
  have l := hn.limited.mul (((Limited.ofNat 200).mul P.good.limited).mul .one)
  let D := max r (max S.C c)
  refine ⟨D,e,η,l.max (g.C.max hc.limited),u,t,pos,h,fun s => ?_⟩
  specialize spr s
  transfer +zeta [spr,b]
  rw [b] at spr
  rw [Nat.cast_ofNat]
  exact ⟨spr,le_max_of_le_right (le_max_right ..),le_max_of_le_right (le_max_left ..),le_max_left ..⟩

open Wire.Register

private theorem writes [Current] :
    ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
      ∀ {P : Protocol S} {W : P.Lineup}, Timed W →
      ∀ {R : ★ Region}, Fit S R →
      ∀ {n : Ix} {x : S.PhaseSection n} {y}, Seed W R x y →
      ∀ {O : ★ VariationTuple} {V : ★(TensorPresentation O n.α)},
        (∀ v : S.Visitor, ☆(V.Hit (⬡(v.p.aut)).toRingHom ⬡(v.phase.s) ⬡(v.phase.τ) ⬡(x v))) →
      ∀ {q : P.GridSite} {w : horn n R} {D e η : ★ ℝ} {d : ★ ℕ},
      Limited D → Tiny (e/η) → Tiny η → 0 < η → Huge (η*S.ρ) → Standard d →
      ☆(GridCalibration V d (⬡(q.pick)).aut.toRingHom (GridEstimates.pitch ⬡(S.k) ⬡(S.C) ⬡(q.β)) w
        ⬡(W q.thermalData) D e (slush ⬡(S.k))) →
        ∃ z : SystemData n R q.thermalData.arena, ∀ θ, RadialMatching q w (z.play θ) θ η ∧ SampleMatch y q (z.play θ) θ := by
  have f : Budgeted tours := by unfold tours columns; fun_prop
  eventually M =>
  intro _ S g P W i R fit n x y seed O V hit q w D e η d l u t pos h hd sung

  obtain ⟨z,en⟩ : ∃ z : SystemData n R q.thermalData.arena, ∀ θ, ∃ a : (stereo n R).Register q.thermalData.arena,
      z.play θ = recenter q a ∧ a.Caps P.t ∧
      ☆(Test ⬡(W q.thermalData) D e (tours d) a (w θ)) ∧
      ∃ τ : ★ ℂ, cnorm ☆(Puiseux.q τ) = S.rw ∧
        ☆(∀ b, V.Hit (⬡(q.pick)).aut.toRingHom (DiagramBounds.swirl ⬡(S.k ^ q.β) θ) τ b →
          dist a (b.rawSong ⬡(W q.thermalData) R) ≤ slush ⬡(S.k)) := by
    transfer +merge [sung]
    choose a h using sung
    exact ⟨fun θ => Arena.shift _ (a θ) (-(‹Therm›).l),fun θ => ⟨a θ,rfl,h θ⟩⟩
  refine ⟨z,fun θ => ?_⟩
  obtain ⟨a,r,b,c,τ,m,witness⟩ := en θ
  rw [r]
  refine ⟨‡whisper g i fit seed.fin t pos h ⟨D,e,_,l,u,‡f d hd,?_⟩,?_⟩
  · transfer +merge [b,c]; exact ⟨c,b⟩
  let p : S.Phase q.β := ⟨☆(DiagramBounds.swirl ⬡(S.k ^ q.β) θ),τ,
    by transfer; exact DiagramBounds.norm_swirl ..,m⟩
  refine ⟨p,rfl,?_⟩
  rw [show (recenter q a).shift _ = a by simpa using ShiftKit.shift_back a P.t.lo 0]
  apply (seed.rep ⟨q,p⟩).of_near (fit.small _ seed.fin).narrow b

  apply Limited.div_huge _ g.k.log.sqrt
  apply (Limited.ofNat 4).of_le
  · transfer +merge; exact dist_nonneg
  specialize hit ((⟨q,p⟩:P.Tick).visitor)
  transfer +merge +zeta [hit,witness,g.k.pos]
  rw [dist_comm,Nat.cast_ofNat]
  refine (witness _ hit).trans ?_
  exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith))

private lemma admits :
    ∀ᵂ M, ∀ (d c N : ★ ℕ) (C : ★ ℝ), Standard d → Standard c → Standard N → Limited C →
      ∃ u : ★ ℕ, Standard u ∧ C ≤ u ∧ ☆(charge d c N ≤ u) := by
  have f : Budgeted depth := by unfold depth columns; fun_prop
  eventually M =>
  intro d c N C hd hc hN l
  have t : Standard 2 := standard_ofNat 2
  have ch : Standard ☆(charge d c N) := by
    convert (t.mul ((‡standard_pow t (‡f _ hd)).mul hc)).add hN using 1
    transfer; rfl
  obtain ⟨n,a⟩ := l.exists_nat_gt
  refine ⟨_,ch.max (standard_natCast n),a.le.trans ?_,?_⟩
  · transfer; exact_mod_cast le_max_right _ _
  · transfer; exact le_max_left ..

theorem clippedMesh [Current] (ge : ChartConditions) (walk : Walk) : TransportSynthesis := by
  obtain ⟨c₀,_,steps⟩ := walk
  eventually M =>
  intro _ S g P W i R fit n x y seed
  let c := ☆c₀
  have hc : Standard c := ‡(standard_fixed c₀)
  obtain ⟨O,V,d,j,hd,br,hit⟩ := ‡Scale.boundedPresentation seed.power
  obtain ⟨p,N,m,hN,hm,pro⟩ := ‡ge g fit j hd br hc
  obtain ⟨b,pub⟩ : ∃ b : pack n R,
      ☆(GridTest ⟨n,R⟩ V ⬡(S.L) d c N m ⬡(S.k) ⬡(S.C) ⬡(S.b₀) ⬡(S.b₁) ⬡(S.X) b) := by
    have big : 16 ≤ S.k := ((Limited.ofNat 16).lt g.k).le
    transfer +zeta [big,g.C_one,br,pro]
    exact publicize (by simpa using big) ‹_› br steps pro
  have := ‡IndexWorld.event
  have hn : Standard n.card := (Ix.finite_iff n).mp seed.fin
  obtain ⟨D,e,η,l,t,ty,pos,h,pal⟩ := ‡palette g i R hn hc hd hN br
  obtain ⟨u,hu,high,lo⟩ := ‡admits d c m S.C hd hc hm g.C

  have picks (q : P.GridSite) :
      ☆(b.p.Aired (⬡(q.pick)).σ (GridEstimates.pitch ⬡(S.k) ⬡(S.C) ⬡(q.β))) ∧
      ☆(UniformSlices N c d (GridEstimates.pitch ⬡(S.k) ⬡(S.C) ⬡(q.β)) ⬡(sound b q)) ∧
      ☆(GridCalibration V d (⬡(q.pick)).aut.toRingHom (GridEstimates.pitch ⬡(S.k) ⬡(S.C) ⬡(q.β))
        ⬡(sound b q) ⬡(W q.thermalData) D e (slush ⬡(S.k))) := by
    have win : S.b₀ ≤ q.β ∧ q.β ≤ S.b₁ := q.d.window
    generalize hpick : q.pick = k
    specialize pal q.thermalData
    transfer +merge [win,pub,pal,hpick]
    rw [hpick]
    obtain ⟨a,b,f⟩ := pub.picks k win
    exact ⟨a,b,f pal⟩
  refine ⟨b,u,η,hu,high,?_,ty,pos,fun q => (picks q).1,
    fun q => ‡shines g hc hd hN hn (picks q).2.1,
    fun q => ‡writes g i fit seed hit l t ty pos h hd (picks q).2.2⟩
  transfer +merge [pub,lo]; exact pub.bill _ lo

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
