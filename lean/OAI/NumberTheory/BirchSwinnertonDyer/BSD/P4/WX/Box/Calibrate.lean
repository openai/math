module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See

/-!
# Capturing families of dressed cells in a window

Suppose the box is itself sound, so its sections in observations
are represented. If it sees the indicated dress at every point, the
representative can be chosen with pointwise raw projectives definitionally
those dressed projectives, and calibrated, meaning the chosen representing
iso induces all the pointwise comparisons. This file treats calibration.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log Skip

namespace WX.Box

variable {C : Context} {g : Glass C.R} {W V : WX C}
variable {x y : W.Box} {D E : W.α → Dress C}

/-- Family capture. -/
structure CapturesG (x : W.Box) (g : Glass C.R) (D : W.α → Dress C) : Prop where
  sound : x.SoundG g
  sees : ∀ i, x.SeesG g i (D i)

abbrev Captures (x : W.Box) := x.CapturesG (.clear _)

namespace CapturesG
variable (h : x.CapturesG g D)

include h in
lemma step {s : W.Step V} {y : V.Box} (e : s.MatchBox x y)
    (hy : y.BlankG g) :
    y.CapturesG g (fun j => D (s.r j)) :=
  ⟨s.sound h.sound hy e,fun _ => (h.sees _).step e hy⟩

include h in
lemma more (k : g.Over) :
    x.CapturesG (g.trans k) D :=
  ⟨h.sound.more k,fun i => (h.sees i).more k⟩

lemma push (h : x.Captures D) (g : Glass C.R) : x.CapturesG g D :=
  h.more g

include h in
lemma regauge {a : ∀ i, Gauge (D i).raw} (ha : ∀ i, (a i).Over (C.inBlock (D i).support)) :
    x.CapturesG g (fun i => (D i).regauge (a i)) :=
  ⟨h.sound,fun i => (h.sees i).regauge (ha i)⟩


lemma of_sees (one : Subsingleton W.α)
    {i} {X : Dress C} (e : x.SeesG g i X) :
    x.CapturesG g (fun _ => X) :=
  ⟨e.sound one,fun j => one.elim i j ▸ e⟩

variable {v w : W.vpG g}

/-- A representative is calibrated if its pointwise raws are the
indicated dressed raws, and its representing iso gives the pointwise
seeing isos after evaluation. -/
structure Calibrated (r : RepBy (x.secG g) v) : Prop where
  raw (i) : v.raw i = (D i).rawG g
  ray (i) :
    (h.sees i).ray = r.skip ≫ₛ repSkip (VP.eval i) (eqToHom (raw i))

lemma calibrated_iff {r : RepBy (x.secG g) v} (e : ∀ i, v.raw i = (D i).rawG g) :
    h.Calibrated r ↔ ∀ i, ((h.sees i).cmp r).hom = eqToHom (e i) := by
  constructor
  · intro c i
    apply (repSkip_inj (VP.eval i)).mp
    exact r.tight.cancel rfl (((h.sees i).ray_cmp r).symm.trans (c.ray i))
  · intro p
    refine ⟨e,fun i => ?_⟩
    rw [(h.sees i).ray_cmp r,p]

lemma calibrated_post (r : RepBy (x.secG g) v) (t : v ≅ w)
    (e : ∀ i, w.raw i = (D i).rawG g)
    (f : ∀ i, ((h.sees i).cmp r).hom = t.hom.raw i ≫ eqToHom (e i)) :
    h.Calibrated (r.post t) := by
  refine ⟨e,fun i => ?_⟩

  rw [(h.sees i).ray_cmp r, f, RepBy.skip_post, Skip.assoc, repSkip_left]; rfl

namespace Calibrated
variable {h} {k : y.CapturesG g E}
variable {r : RepBy (x.secG g) v} {t : RepBy (y.secG g) w}

set_option backward.isDefEq.respectTransparency false in
lemma rel (c : h.Calibrated r) (d : k.Calibrated t) (i)
    {f a} (p : r.Rel t f a) :
    a.raw i ≫ eqToHom (d.raw i) =
      eqToHom (c.raw i) ≫ (h.sees i).send (k.sees i) f := by
  apply (repSkip_square (VP.eval i) _ _ a _).mp
  apply r.tight.cancel
  · rw [seq_base,seq_base,repSkip_base,repSkip_base]
    change 𝟭 _ ⋙ _ = _ ⋙ 𝟭 _
    rw [Functor.id_comp,Functor.comp_id]
  rw [← reassoc p.skip,← d.ray,SeesG.send_ray,c.ray,Skip.assoc]

lemma cmp (c : h.Calibrated r) {u : RepBy (x.secG g) w}
    (d : h.Calibrated u) (i) :
    (r.cmp u).hom.raw i = eqToHom ((c.raw i).trans (d.raw i).symm) := by
  apply (cancel_mono (eqToHom (d.raw i))).mp
  rw [c.rel d i (r.rel_cmp u),SeesG.send_id,Category.comp_id,eqToHom_trans]


lemma step {y : V.Box} (c : h.Calibrated r) {s : W.Step V}
    (e : s.MatchBox x y) (hy : y.BlankG g) :
    (h.step e hy).Calibrated
      ((r.change (s.pullG g)).pre (s.secIso h.sound.blank hy e).symm) := by
  refine ⟨fun i => c.raw _,fun i => ?_⟩
  apply (s.tight_skip h.sound.blank hy e).cancel
  · rw [seq_base,repSkip_base,SeesG.ray_base]
    exact (Functor.id_comp _).symm
  have a := r.push_skip _ (s.secIso h.sound.blank hy e)
  rw [(h.sees _).step_ray s _ e,c.ray]
  symm
  refine (reassoc a _).trans ?_
  rw [repSkip_seq_id]; rfl

lemma more (c : h.Calibrated r) (m : g.Over) :
    (h.more m).Calibrated
      ((r.change (m.pushVP W)).pre (x.moreSec g m).symm) := by
  refine ⟨fun i => congrArg m.push.obj (c.raw i),fun i => ?_⟩
  apply (x.tight_skip g m).cancel
  · rw [seq_base,repSkip_base,SeesG.ray_base]
    exact (Functor.id_comp _).symm
  have a := r.push_skip _ (x.moreSec g m)
  rw [(h.sees i).more_ray,c.ray,Skip.assoc,repSkip_id_seq]
  symm
  refine (reassoc a _).trans ?_
  rw [repSkip_seq_id]
  have e : m.push.map (eqToHom (c.raw i)) = eqToHom (congrArg m.push.obj (c.raw i)) :=
    eqToHom_map ..
  rw [e]
  rfl


end Calibrated
end CapturesG

/-- A sound box at a family of good addresses, with sharp supports,
so any representative of its section can be used as gauge. -/
structure Recognizes (x : W.Box) (A : W.α → TCell) (s : W.α → Set ℝ) : Prop where
  sound : x.Sound
  good (i) : (A i).Good C (s i)
  subset (i) : s i ⊆ W.range i
  addr (i) : x.addr i = A i
  support (i) : W.support i = C.model.spread (s i)

namespace Recognizes

variable {A : W.α → TCell} {s : W.α → Set ℝ} (h : x.Recognizes A s)

include h in
lemma sees (i) : x.Sees i ((A i).dress C (s i)) :=
  ⟨h.sound.blank,(h.good i).valid,h.subset i,h.addr i⟩

variable {v : W.vp} (r : RepBy x.sec v) (i : W.α)

/-- The gauge determined by the given representative. -/
abbrev basis : Gauge ((A i).raw C (s i)) :=
  Gauge.ofIso (v.raw i) ((h.sees i).cmp r).symm

lemma over : (h.basis r i).Over (C.inBlock (s i)) := by
  have q := (h.sees i).cmp_over r
  rw [h.support] at q
  exact ⟨Gauge.valid_ofIso _ _,q.2,q.1⟩

abbrev dress : Dress C :=
  ⟨A i,s i,h.basis r i⟩

lemma valid : (h.dress r i).Valid :=
  ⟨h.good i,h.over r i⟩


lemma captures : x.Captures (h.dress r) :=
  ⟨h.sound,fun j => ⟨h.sound.blank,h.valid r j,h.subset j,h.addr j⟩⟩

lemma calibrated : (h.captures r).Calibrated r := by
  refine ⟨fun _ => rfl,fun j => ?_⟩
  rw [SeesG.ray_basis]
  let e := (h.sees j).cmp r
  change (h.sees j).ray ≫ₛ here ((reps _).map e.inv) = _
  rw [(h.sees j).ray_cmp r,Skip.assoc,repSkip_right]
  exact congrArg (fun f => r.skip ≫ₛ repSkip (VP.eval j) f) e.hom_inv_id

end Recognizes
end WX.Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
