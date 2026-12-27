module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Chorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.JoinMat.Join
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Mates

/-!
# Crystalline joining preserves total slope
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common Common.Hodge Module
open scoped TensorProduct BSD.ModuleTop
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}
  {V : CRep ℚ_[p] (Gp p)}


open Filter
variable {L : Base p} {X Y : Word L} {c : X.Coords} {d : Y.Coords}

namespace JoinGlue
variable (s : JoinGlue c d) (l : Lamp p) (ρ : L →ₐ[ℚ_[p]] l.K)

private def price : l.D.R :=
  ∏ i, s.fees.fee p l.D.w i

private lemma away : l.D.Away (s.price l) := by
  unfold price
  constructor
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by
      rw [JoinFees.fee,l.D.bottom_shift]
      exact_mod_cast (s.fees.pos i).ne')
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => l.top_shift_ne _)

private lemma top_bij (a : l.K) :
    Bijective ((s.pt ρ).cube a l.b).h1 :=
  (( (s.pt ρ).arrow a l.b l.D.b_small (fun _ => l.shift_ne _) ).quasi
    (fun _ => isUnit_iff_ne_zero.mpr (l.shift_ne _))).bij1

variable (hx : X.Shines c l.b) (hy : Y.Shines d l.b)
include hx hy

private lemma vert_bij : Bijective ((s.pt ρ).vert l.b) := by
  have e : ⇑((s.pt ρ).vert l.b) =
      (Y.proj d ρ 1 l.b) ∘ ((s.pt ρ).cube 1 l.b).h1 ∘ (hx.up ρ 1) := by
    funext x
    rw [Function.comp_apply,Function.comp_apply,(s.pt ρ).proj,hx.proj_up]
  rw [e]
  exact hy.proj_bij.comp ((s.top_bij l ρ 1).comp (hx.up ρ 1).bijective)

omit hx hy in
private lemma arrow_gap {A B : Tray D} (ha : A.Ready) (hb : B.Ready)
    (f : Trio.Hom A.disc B.disc)
    (g : Trio.Hom A.bot B.bot)
    (h : Trio.Hom A.top B.top)
    (lo : B.low.comp (υ := D.bot.toRingHom) f = g.comp A.low)
    (hi : B.high.comp (υ := D.top.toRingHom) f = h.comp A.high)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : Basis ι K A.bot.H1) (a' : Basis ι K A.top.H1)
    (z : Basis ι K B.bot.H1) (z' : Basis ι K B.top.H1)
    {q : κ → D.R} (e : Trio.Arrow f q) (hn : ∀ i, q i ≠ 0) (hj : D.Away (∏ i, q i))
    (hx : ∀ i, g.h1 (a i) = z i) (hy : ∀ i, h.h1 (a' i) = z' i) :
    B.gap z z' = A.gap a a' + D.diff (∏ i, q i) :=
  Tray.gap_arrow ha hb (f := Tray.mkHom A B f g h lo hi) hx hy (Tray.Hom.owes _ e hn) hj

private lemma common {ι : Type} [Fintype ι]
    (x : Basis ι l.K (X.Parts l.K)) (y : Basis ι l.K (X.coker c l.b)) :
    ∃ (x' : Basis ι l.K (Y.Parts l.K)) (y' : Basis ι l.K (Y.coker d l.b)),
      ∀ a (ha : X.Test ρ a) (hb : Y.Test ρ a),
        hy.beam l.D hb x' y' = hx.beam l.D ha x y + l.D.diff (s.price l) := by
  let e := LinearEquiv.ofBijective _ (s.vert_bij l ρ hx hy)
  refine ⟨x.map (s.pt ρ).dr,y.map e,?_⟩
  intro a ha hb
  have hn : ∀ i, s.fees.fee p l.D.w i ≠ 0 := fun _ => l.disc_shift_ne _
  have low (i) :
      ((s.pt ρ).cube a 0).h1 (x.map (hx.down ha) i) =
        (x.map (s.pt ρ).dr).map (hy.down hb) i := by
    rw [Basis.map_apply,Basis.map_apply,Basis.map_apply,hx.down_apply,hy.down_apply]
    exact (s.pt ρ).exp a (x i)
  have high (i) :
      ((s.pt ρ).cube a l.b).h1 (y.map (hx.up ρ a) i) =
        (y.map e).map (hy.up ρ a) i := by
    apply hy.proj_bij.1
    rw [Basis.map_apply,Basis.map_apply,Basis.map_apply,(s.pt ρ).proj,hx.proj_up,hy.proj_up]
    rfl
  exact arrow_gap (hx.ready l.D ha) (hy.ready l.D hb)
    ((s.pt (l.D.extCoeff ρ)).cube (algebraMap l.K l.D.R a) l.D.w) ((s.pt ρ).cube a 0) ((s.pt ρ).cube a l.b)
    (s.natural l.D.bot.toAlgHom l.D.bot.cont (l.D.bot_extCoeff ρ) (l.D.bot_const a) l.D.bot_w)
    (s.natural l.D.top.toAlgHom l.D.top.cont (l.D.top_extCoeff ρ) (l.D.top_const a) l.D.top_w)
    (x.map (hx.down ha)) (y.map (hx.up ρ a))
    ((x.map (s.pt ρ).dr).map (hy.down hb)) ((y.map e).map (hy.up ρ a))
    ((s.pt (l.D.extCoeff ρ)).arrow (algebraMap l.K l.D.R a) _ l.D.small hn) hn (s.away l) low high

end JoinGlue

namespace JoinMat

variable (m : JoinMat X Y) (l : Lamp p) (ρ : L →ₐ[ℚ_[p]] l.K)
include m

private lemma delta (a : l.K) (ha : X.Test ρ a) (hb : Y.Test ρ a) :
    X.totalDelta ρ a = Y.totalDelta ρ a := by
  rw [Word.totalDelta_eq ha,Word.totalDelta_eq hb,m.prod_euler ρ a,m.prod_euler_dual ρ a]

lemma speed_join (s : JoinGlue c d)
    (hx : X.Shines c l.b) (hy : Y.Shines d l.b)
    (hρ : Nonempty (L →ₐ[ℚ_[p]] l.K)) :
    ∑ i, speed (X.V i) l = ∑ i, speed (Y.V i) l := by
  obtain ⟨ρ⟩ := hρ
  obtain ⟨a,t,⟨ha,ha'⟩,⟨ht,ht'⟩,e⟩ :=
    two_tests p ((X.eventually_test ρ).and (Y.eventually_test ρ))
  obtain ⟨⟨x⟩,⟨y⟩⟩ := hx.frames
  obtain ⟨x',y',cmp⟩ := s.common l ρ hx hy x y
  have h := hy.beam_diff l.D ha' ht' x' y'
  rw [cmp a ha ha',cmp t ht ht',add_sub_add_right_eq_sub,
    hx.beam_diff l.D ha ht x y,e,mul_one,mul_one,
    m.delta l ρ a ha ha',m.delta l ρ t ht ht'] at h
  simp only [speed,Finset.sum_add_distrib,←Finset.sum_mul,←Nat.cast_sum]
  rw [add_left_cancel h,m.sum_rank]

theorem velocity_join (hx : ∀ i, Positive (X.V i)) (hy : ∀ i, Positive (Y.V i))
    (hyw : ∀ i, Weights (base p) (Y.V i) 1 1) :
    ∑ i, velocity (X.V i) = ∑ i, velocity (Y.V i) := by
  choose c hc using fun i => Coord.exists_integral (V := X.V i)
  choose d hd using fun i => Coord.exists_integral (V := Y.V i)
  obtain ⟨s⟩ := m.glue hx hy hyw c d
  unfold velocity
  rw [← map_sum, ← map_sum]
  apply Lamp.limit_congr
  filter_upwards [Lamp.eventually_incl L,
    eventually_all.2 (fun i => (c i).eventually_shines (hc i) (hx i)),
    eventually_all.2 (fun i => (d i).eventually_shines (hd i) (hy i))]
    with l ρ h g
  rw [Finset.sum_apply,Finset.sum_apply]
  exact m.speed_join l s h g ρ

end JoinMat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
