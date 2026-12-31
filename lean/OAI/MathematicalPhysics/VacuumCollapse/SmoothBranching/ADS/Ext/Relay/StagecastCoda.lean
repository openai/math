module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastReprise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastUnary

/-!
# Echoing poses from launch symmetry

Given witnesses for `Take.reprise` through a pure symmetry probe,
test the resulting enlarged-spectator costumes with `Spark.Echo`.
See ADS breact on tile clearance and patches, rgeo
for strip launches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Stage Silo

open DSL Rotate Silo.Passport Stave Spark
open scoped Matrix

section
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

class RepriseTheory : Prop where
  single [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {t : Toll} {a : Take} {v} :
    p.OK → a.Valid p → Spark.Entry (a.costume t).sky → a.Coda v →
      ∃ σ, Spark.Echo.Repeats ((a.costume t).sky.pull v) σ
  double [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {t : Toll} {a d : Take} {i} {B : Spark.Bond K} {v} :
    p.OK → a.Valid p → d.Valid p → Spark.Entry (a.costume t).sky → Spark.Entry (d.costume t).sky →
    (B.weak = true → a.Concord d i B.roll) → a.Coda v → d.Coda v →
      let c := (a.costume t).sky.pull v
      let f := (d.costume t).sky.pull v
      ∃ σ τ, Spark.Echo.Repeats c σ ∧ Spark.Echo.Repeats f τ ∧
        Spark.Echo.Cancels c f i (B.pull (fun u => v u 2)) σ τ

end

/-! ## Lens locality through change of frame -/

section
variable [Zoom]

namespace Lens.Shot

variable {f g : Half K} {i : Iso} {a b : Coord K}

private theorem metric_shift (i u v : Iso) (G : RM) :
    let J := ((u.trans i).trans v.symm).m
    Jᵀ * (v.mᵀ * G * v.m) * J = u.mᵀ * (i.mᵀ * G * i.m) * u.m := by
  simp only [Iso.m_trans, Iso.m_symm, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
  rw [← mul_assoc v.m v.mᵀ, v.orth', one_mul,
    ← mul_assoc v.m v.mᵀ, v.orth', one_mul]

theorem Mirrors.breeze (h : Mirrors i.m i.a f.shot g.shot a b) (u v : Iso) :
    let j := (u.trans i).trans v.symm
    Mirrors j.m j.a (f.breeze u).shot (g.breeze v).shot a b := by
  apply h.mono
  intro d hd
  obtain ⟨(pos : _ = i.pos _), metric⟩ := hd
  dsimp only
  rw [Half.breeze_hit, Half.breeze_hit, Half.breeze_g, Half.breeze_g,
    ← metric, metric_shift]
  refine ⟨?_, rfl⟩
  change _ = (((u.trans i).trans v.symm).pos _)
  rw [Iso.pos_trans, Iso.pos_trans, Iso.pos_pos_symm, pos]

theorem Local.breeze (h : Local i.m i.a f.shot g.shot a b) (u v : Iso) :
    let j := (u.trans i).trans v.symm
    Local j.m j.a (f.breeze u).shot (g.breeze v).shot a b :=
  { h with mirrors := fun hs => (h.mirrors hs).breeze _ _ }

end Lens.Shot

/-- The launch increments determine these differentials.
Only one snapshot needs regularity for this argument. -/
private theorem dif_same [ArcTheory] {Y : Type} [AddCommGroup Y] [Module K Y]
    [Prices Y] [Arcs Y] [Cart Y] {f g : Launch K → Y} {a b}
    (hf : HolAt f a)
    (e : ∀ᶠ d in nhdsZ 0, g (b + d) - g b = f (a + d) - f a) :
    difZ g b = difZ f a := by
  funext v
  apply HasDifZ.difZ
  apply hasDifZ_iff_limZ.mpr
  apply (hf.hasDifZ v).limZ.congr
  have tend : Filter.Tendsto (fun t : K => t • v) (nhdsZ 0) (nhdsZ 0) := by
    simpa only [zero_add] using (limZ_line 0 v).tendsto
  exact ((tend.eventually e).filter_mono puncturedZ_le).mono (fun t e => by dsimp only; rw [e])

/-- Choose shifts along a pose. We don't require continuation:
at each point, start again with a match to zero. -/
def Coda.stamp (A : K → Rhyme) : Stamps :=
  fun e b => ∀ u ∈ delta, b u = ((b 0).1 + A u e, (b 0).2)

namespace Coda

structure Couple (f g : Half K) (a b : Coord K) : Prop where
  paint : f.EchoPaint g a b
  mesh : g.shot.mesh b.1 = f.shot.mesh a.1
  fine : difZ g.fine b.1 = difZ f.fine a.1
  like : Lens.Shot.Local 1 0 f.shot g.shot a b

private theorem visible {f : Half K} {s a} (h : Bright (f.haze s a)) : f.Visible a :=
  let ⟨_, hp, le⟩ := h
  .inl ⟨s, lt_of_lt_of_le (by simpa using K.real_strictMono hp) le⟩

private theorem repeats_of_couple {c : Costume K} {A : K → Rhyme} (zero : A 0 = 0)
    (nom : Fixed c.nom)
    (couple : ∀ e u, u ∈ delta → ∀ a b, b = (a.1 + A u e, a.2) →
      (c.half e 0).Visible a ∨ (c.half e u).Visible b →
      Couple (c.half e 0) (c.half e u) a b) :
    Echo.Repeats c (stamp A) := by
  refine ⟨nom, ?_⟩
  intro e u hu b hb
  let a : Label := fun t => (b.1 - A u e + A t e, b.2)
  have st : stamp A e a := by intro t _; simp [a, zero]
  have endpt : a u = b := by simp [a]
  rw [← endpt] at hb
  have bright : Bright ((c.half e 0).haze c.short (a 0)) := by
    rwa [← (couple e u hu _ _ (st _ hu) (.inr (visible hb))).paint.haze]
  have duet t ht := couple e t ht _ _ (st t ht) (.inl (visible bright))
  refine ⟨a, ?_, st, endpt⟩
  exact {
    bright := bright
    light := fun t ht => (duet t ht).paint.light
    mark := fun t ht => (duet t ht).paint.mark _
    haze := fun t ht => (duet t ht).paint.haze _
    plus := fun t ht => (duet t ht).paint.plus
    minus := fun t ht => (duet t ht).paint.minus
    shine := fun t ht => (duet t ht).paint.shine
    canvas := fun t ht => (duet t ht).paint.canvas
    hinge := fun t ht => (duet t ht).paint.hinge
    mesh := fun _ t ht => (duet t ht).mesh
    fine := fun _ t ht => (duet t ht).fine
    alike := fun t ht => (duet t ht).like }

end Coda
end

/-! ## Echoing a pose -/

variable [Request] [Design] [Forecast] [PiecerAll]

namespace Coda
section
variable [Zoom]
open Relay.Mirror (yaw_id)

abbrev Spins (a : Take) (v : K → Sky) (u : K) : Rhyme → Prop :=
  a.Spin (v 0 2) (v u 2) (v u 0 - v 0 0) (v u 1 - v 0 1)

abbrev Agrees (a d : Take) (v : K → Sky) (i : Bool) (B : Bond K) (u : K) :=
  a.Agree d (v 0 2) (v u 2) i B.roll

variable {t : Toll} {a d : Take} {v : K → Sky} {i : Bool} {B : Bond K}

section
variable [Block] [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
variable [MatchedTheory] [ArcTheory]

theorem repeats {p : Province} {A : K → Rhyme}
    (hp : p.OK) (ha : a.Valid p) (ent : Entry (a.costume t).sky) (hv : a.Coda v)
    (zero : A 0 = 0) (spin : ∀ u ∈ delta, Spins a v u (A u)) :
    Echo.Repeats ((a.costume t).sky.pull v) (stamp A) := by
  apply repeats_of_couple zero
  · intro u hu
    funext x
    have m := (hv u hu).1.breeze (wind (v 0)) (wind (v u))
    rw [yaw_id (v 0) (v u)] at m
    have n := m (x := x) trivial
    rw [Iso.pos_ident, Iso.m_ident, one_mul, Matrix.transpose_one, mul_one] at n
    exact n
  · rintro e u hu b _ rfl vis
    have launch := spin u hu e b.1 b.2
    have m := (MatchedTheory.matched hp ha (hv u hu).1 (spin u hu)).through e b.1 b.2
    rw [Bool.xor_false] at launch m
    obtain ⟨paint, shift, _⟩ := launch vis
    let f := ((a.costume t).sky.pull v).half e
    have lift : HolAt (fun l => (v 0, l)) b.1 := (HolAt.const _).pair .id
    refine ⟨⟨paint.haze, paint.mark, paint.flag, paint.light, paint.shine, paint.plus, paint.minus,
      paint.canvas, paint.hinge⟩, ?_, ?_, ?_⟩
    · have d : difZ (f u).shot.knit (b.1 + A u e) = difZ (f 0).shot.knit b.1 :=
        dif_same (HolAt.comp ⟨_, (ent.escort e).knit.hol _⟩ lift :) shift.knit
      change (f u).shot.mesh (b.1 + A u e) = _
      unfold Lens.Shot.mesh
      rw [d]
    · exact dif_same (HolAt.comp ⟨_, (ent.escort e).fine.hol _⟩ lift :) shift.fine
    · have h := (m vis).2.breeze (wind (v 0)) (wind (v u))
      rw [yaw_id (v 0) (v u)] at h
      exact h

end

theorem cancels {A D : K → Rhyme}
    (agree : B.weak = true → ∀ u ∈ delta, Agrees a d v i B u (A u) (D u)) :
    Echo.Cancels ((a.costume t).sky.pull v) ((d.costume t).sky.pull v)
      i (B.pull (fun u => v u 2)) (stamp A) (stamp D) := by
  intro weak e b c _ sb r sc mk meet
  have here : (a.half e (v 0 2)).win.pos (b 0) = (d.half i (v 0 2)).win.pos (c 0) := by
    exact Function.LeftInverse.injective ((wind (v 0)).pos_pos_symm) meet
  let s u := slip e (a.half e (v u 2)) (B.roll (v u 2)) (b u) (c u)
  change Arc s
  apply (Arc.const (s 0)).congr
  intro u hu
  have ag := agree weak u hu e (b 0) (c 0) (mk 0 zero_mem_delta) r.bright here
  rw [mul_sub] at ag
  unfold s
  rw [sb u hu, sc u hu]
  exact (sub_eq_sub_iff_sub_eq_sub.mp ag).symm

theorem spins_zero : Spins a v 0 0 := by
  rw [Spins, sub_self, sub_self]
  exact a.spin_zero _

end
end Coda

variable [Block] [Aperture] [Vista] [Bell] [Rider] [MatchedTheory] [ArcTheory]
open Coda

theorem RepriseTheory.derive
    (hr : ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] (r : Role), r.Reprise) : RepriseTheory where
  single {_ _ _ _ _ _ a v} hp ha ea hv := by
    have aux : ∀ u ∈ delta, ∃ A, Spins a v u A ∧ (u = 0 → A = 0) := by
      intro u hu
      by_cases h : u = 0
      · subst u
        exact ⟨0, spins_zero, fun _ => rfl⟩
      · obtain ⟨_, m⟩ := (hr _ hp rfl ha).spin _ _ _ _ (hv u hu)
        exact ⟨_, m, fun e => (h e).elim⟩
    choose! A s z using aux
    exact ⟨stamp A, repeats hp ha ea hv (z _ zero_mem_delta rfl) s⟩
  double {_ _ _ _ _ _ a d i B v} hp ha hd ea ed join ca cd := by
    have aux : ∀ u ∈ delta, ∃ A D, Spins a v u A ∧ Spins d v u D ∧
        (B.weak → Agrees a d v i B u A D) ∧ (u = 0 → A = 0 ∧ D = 0) := by
      intro u hu
      by_cases h : u = 0
      · subst u
        exact ⟨0, 0, spins_zero, spins_zero, fun _ => a.agree_zero _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩
      by_cases w : B.weak
      · obtain ⟨_, _, sa, sd, ok⟩ := join w _ _ _ _ (ca u hu) (cd u hu)
        exact ⟨_, _, sa, sd, fun _ => ok, fun e => (h e).elim⟩
      · obtain ⟨_, sa⟩ := (hr _ hp rfl ha).spin _ _ _ _ (ca u hu)
        obtain ⟨_, sd⟩ := (hr _ hp rfl hd).spin _ _ _ _ (cd u hu)
        exact ⟨_, _, sa, sd, fun e => (w e).elim, fun e => (h e).elim⟩
    choose! A D sa sd agree zero using aux
    obtain ⟨za, zd⟩ := zero _ zero_mem_delta rfl
    exact ⟨stamp A, stamp D, repeats hp ha ea ca za sa, repeats hp hd ed cd zd sd,
      cancels (fun w u hu => agree u hu w)⟩

/-! ### Providers from the unary actors -/

variable [Unary]

theorem repriseTrial : RepriseTheory := RepriseTheory.derive (fun r => (Unary.score r).reprise)

variable [Press] [Head] [Harmony]

omit [ArcTheory] in
theorem sings : Sing := Sing.derive (fun r => (Unary.score r).reprise)

theorem refrain [Stave.Theory] : Refrain := Refrain.derive (fun r => (Unary.score r).reprise)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.repriseTrial
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.sings
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.refrain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
