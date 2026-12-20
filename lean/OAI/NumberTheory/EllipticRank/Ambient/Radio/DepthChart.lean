module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.MarkerBuoy
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Raft
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Echo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
open Filter
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook]
    {p : HPrime} {o : Obs z.G} (hp : z.cfg.Has p)
include hp

lemma sonar_sail {x} (hx : z.Size x)
    {m : z.H.Pin o z.Sock} (hm : m ∈ₕ z.flood p (z.sail x))
    {X : z.cfg.soil p} (h : z.cfg.sea ≤ X) :
    m ∈ₕ z.lock (z.sail x) z.halyard X ↔
      ∀ᶠ ω in z.sonar p o, ω.color (z.H.act z.pull m) ∈ₗ X := by
  apply z.sonar_lock (z.cued_sail hx) hm hp _ h (color := fun ω => ω.color (z.H.act z.pull m))
  intro b g k
  simp_rw [z.pigment_halyard]
  exact z.reading _ hm hp k (b.bench.short_cube hx k.projects)

variable [z.Starry] {i j : z.Bit o}

lemma sonar_raft (m : i ∈ₕ z.fleet p)
    {X : z.cfg.soil p} (h : z.cfg.sea ≤ X) :
    i ∈ₕ z.raft X ↔
      ∀ᶠ ω in z.sonar p o, ω.color i ∈ₗ X := by
  obtain ⟨a,ha,rfl⟩ := (z.anchor p).lift m
  rw [raft,(z.anchor p).mem (z.lock_le z.aboard ..) ha]
  exact z.sonar_sail hp z.size_master ha h

lemma sonar_raft₂ (m : i ∈ₕ z.fleet p) (n : j ∈ₕ z.fleet p)
    {X : z.cfg.ground p} (h : z.cfg.sea ≤ X) :
    i.pair j ∈ₕ z.raft₂ X ↔
      ∀ᶠ ω in z.sonar p o, z.cfg.zip (ω.color i) (ω.color j) ∈ₗ X := by
  obtain ⟨a,ha,rfl⟩ := (z.anchor p).lift m
  obtain ⟨c,hc,rfl⟩ := (z.anchor p).lift n
  have ac : a.pair c ∈ₕ z.flood p z.masts := by
    rw [masts,z.flood_combine p z.aboard.toFeed z.aboard.toFeed]
    simpa using And.intro ha hc
  have e : z.H.act z.draws (a.pair c) = (z.H.act z.pull a).pair (z.H.act z.pull c) := by
    simp [draws,HX.act_prod]
  rw [← e,raft₂,(z.anchors p).mem (z.lock_le z.together ..) ac]
  refine z.sonar_lock z.together ac hp _ h (color := fun ω => z.cfg.zip
    (ω.color (z.H.act z.pull a)) (ω.color (z.H.act z.pull c))) ?_
  intro b g k
  have l := b.bench.short_cube z.size_master
    (k.projects.trans (z.projects_fst z.mast z.mast))
  have r := b.bench.short_cube z.size_master
    (k.projects.trans (z.projects_snd z.mast z.mast))
  filter_upwards [b.spec hp (b.bench.mild l), b.spec hp (b.bench.mild r)] with D u v
  rw [Session.pointsTo,HX.act_comp,HX.act_comp,
    show z.H.act g b.pin = a.pair c from k.pin] at u v
  rw [pigment_braces]
  rw [HX.act_fst,Pin.fst_pair] at u
  rw [HX.act_snd,Pin.snd_pair] at v
  exact u.zip v

omit hp in
lemma short_read (m : i ∈ₕ z.fleet p) :
    ∀ᶠ b : z.Session p o in atTop, ∃ f, b.bench.Short f ∧ b.pointsTo f = i := by
  obtain ⟨a,ha,rfl⟩ := (z.anchor p).lift m
  filter_upwards [z.reached z.aboard ha] with b e
  obtain ⟨g,k⟩ := e
  refine ⟨_,b.bench.short_cube z.size_master k.projects,?_⟩
  rw [Session.pointsTo,HX.act_comp,show z.H.act g b.pin = a from k.pin]

lemma sonar_track (m : i ∈ₕ z.fleet p) {u v A} (ok : z.cfg.Pass u v A) :
    ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
      ((z.cfg.nib A).hit (ω.color i))
      (ω.color (z.H.act (z.base.track A) i)) := by
  rw [sonar_iff]
  filter_upwards [z.short_read m] with b e
  obtain ⟨_,h,rfl⟩ := e; exact b.spec_track hp ok h

lemma sonar_diff (m : i ∈ₕ z.fleet p) (n : j ∈ₕ z.fleet p) :
    ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
      (ω.color (i-j)) (ω.color i - ω.color j) := by
  rw [sonar_iff]
  filter_upwards [z.short_read m,z.short_read n] with b a c
  obtain ⟨_,h,rfl⟩ := a; obtain ⟨_,k,rfl⟩ := c
  exact b.spec_diff hp h k

lemma sonar_add (m : i ∈ₕ z.fleet p) (n : j ∈ₕ z.fleet p) :
    ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
      (ω.color (i+j)) (ω.color i + ω.color j) := by
  filter_upwards [z.sonar_diff hp (Zone.add_mem _ m n) n] with ω e
  rw [add_sub_cancel_right] at e
  rw [Same,add_comm (ω.color i),← sub_sub]
  exact e.symm.diff

end Run

end OAI.NumberTheory.EllipticRank.Casting
