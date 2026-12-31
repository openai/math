module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalCanonicalFull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath

/-!
# Trimming and transporting the Scri chart

The interior can be trimmed as long as we keep enough near the face.
If we trim causally convexly, signals (including the rays themselves)
to the face and the GH condition are preserved. To trim the extra
information about escape to a cut we require locally around that cut
the entire retained region to survive and physical escape to persist.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section

open SmoothBranching
open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor

variable {M N M' : Mfd 4} {P : Set N} {f : N → M'}

structure Subcollar (c : Collar N) (P D : Set N) : Prop where
  inside : P ⊆ D
  p : P ⊆ c.P
  d : D ⊆ c.D
  full : D ∩ c.P ⊆ P
  op : IsOpen P
  nhds : ∀ ⦃x⦄, x ∈ D → D ∈ 𝓝[c.D] x

namespace Subcollar
variable {c : Collar N} {D : Set N} (s : Subcollar c P D)
include s

lemma face : D \ P ⊆ c.D \ c.P :=
  fun _ hx => ⟨s.d hx.1, fun hp => hx.2 (s.full ⟨hx.1, hp⟩)⟩

lemma chart (h : c.Good) {x e} (hx : x ∈ D) (he : c.Chart x e) :
    Collar.Chart {c with P, D} x e := by
  refine ⟨he.source, he.chart, ?_, he.ratio, he.trace, he.bound⟩
  filter_upwards [he.side, eventually_nhdsWithin_iff.mp (s.nhds hx)] with z hz d
  exact ⟨Iff.trans ⟨fun u => s.d u, d⟩ hz.1,
    Iff.trans ⟨fun u => s.p u, fun hp => s.full ⟨d (h.subset hp), hp⟩⟩ hz.2⟩

lemma good (h : c.Good) : Collar.Good {c with P, D} where
  atlas := h.atlas
  regular := h.regular.mono s.op s.p
  regular_h := h.regular_h.mono s.op s.p
  continuous := h.continuous.mono s.d
  subset := s.inside
  cd _ hx := h.cd _ (s.d hx)
  pos _ hx := h.pos _ (s.p hx)
  conformal _ hx := h.conformal _ (s.p hx)
  same := h.same
  future _ hx := h.future _ (s.face hx)
  chart _ hx := (h.chart _ (s.face hx)).imp fun _ => s.chart h hx.1

lemma sound (h : c.Sound) : Collar.Sound {c with P, D} where
  toGood := s.good h.toGood
  reg := h.reg.imp fun _ u => ⟨s.d.trans u.1, u.2⟩
  mixed _ hx := (h.mixed _ (s.face hx)).imp fun _ e => ⟨s.chart h.toGood hx.1 e.1, e.2⟩

end Subcollar

lemma Trim.scri {a : Bridge M N} (t : Trim a.toCollar P) :
    (a.trim P f).scri = a.scri :=
  Set.ext fun _ => ⟨fun hx => Or.resolve_left hx.1 hx.2, fun hx =>
    ⟨Or.inr hx, fun hp => hx.2 (t.subset hp)⟩⟩

lemma Trim.subcollar {a : Bridge M N} (t : Trim a.toCollar P) (h : a.toCollar.Good) :
    Subcollar a.toCollar P (P ∪ a.scri) where
  inside := subset_union_left
  p := t.subset
  d := union_subset (t.subset.trans h.subset) sdiff_subset
  full := fun _ hx => hx.1.resolve_right (fun hs => hs.2 hx.2)
  op := t.isOpen
  nhds := by
    rintro x (hx|hx)
    · exact mem_of_superset (mem_nhdsWithin_of_mem_nhds (t.isOpen.mem_nhds hx)) subset_union_left
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [eventually_nhdsWithin_iff.mp (t.near x hx)] with y m d
    by_cases hp : y ∈ a.P
    · exact Or.inl (m hp)
    · exact Or.inr ⟨d, hp⟩

namespace Attachment.GoodTrim

variable {a : Attachment M N} (t : a.GoodTrim P)
include t

lemma scri : (a.trim P f).scri = a.scri := t.toTrim.scri

lemma sound (s : a.Sound) : (a.trim P f).Sound :=
  (t.toTrim.subcollar s.toGood).sound s

variable [PathTheory] [PushAPI]
variable {g : Lor M} {R : Set M} {x y z : N} (s : a.Signal g R)
include s

private lemma seen_back (hy : y ∈ a.seen) :
    ∃ z ∈ P, a.h.Causal a.D y z := by
  obtain ⟨_, w, hw, k⟩ := hy
  -- w approximable from interior by outflow
  obtain ⟨z, kz, m, r⟩ := ((s.outflow.frequent hw.1).and_eventually
    ((eventually_nhdsWithin_iff.mp (t.near w hw)).and
      (eventually_nhdsWithin_iff.mp (s.outflow.eventually_right k)))).exists
  exact ⟨z, m (s.phys_of_chron kz), (r kz.left_mem).causal s.continuous⟩

private lemma interval (hx : x ∈ P ∪ a.scri) (hz : z ∈ P ∪ a.scri)
    (k : a.h.Causal a.D x y) (k' : a.h.Causal a.D y z) :
    y ∈ P ∪ a.scri := by
  by_cases hy : y ∈ a.P
  · have px := hx.resolve_right fun h => h.2 (s.past_phys k hy)
    obtain ⟨w, pw, kw⟩ : ∃ w ∈ P, a.h.Causal a.D y w := hz.elim (fun p => ⟨_, p, k'⟩)
      (fun h => t.seen_back s (s.seen_of_causal hy h k'))
    have c := s.past_phys.causal k hy
    have c' := s.past_phys.causal kw (t.subset pw)
    rw [← s.same.causal_rel] at c c'
    exact Or.inl (t.convex c c' px pw)
  exact Or.inr ⟨k.right_mem, hy⟩

lemma causal (hx : x ∈ (a.trim P f).D) (hy : y ∈ (a.trim P f).D) :
    a.h.Causal (a.trim P f).D x y ↔ a.h.Causal a.D x y :=
  ⟨fun k => k.mono (t.toTrim.subcollar s.collar).d, fun k => k.restrict (fun {_} => t.interval s hx hy)⟩

lemma chron (hx : x ∈ (a.trim P f).D) (hy : y ∈ (a.trim P f).D) :
    a.h.Chron (a.trim P f).D x y ↔ a.h.Chron a.D x y :=
  ⟨fun k => k.mono (t.toTrim.subcollar s.collar).d,
    fun k => k.restrict s.continuous (fun {_} => t.interval s hx hy)⟩

lemma seen : (a.trim P f).seen = P ∩ a.seen := by
  have eq : (a.trim P f).scri = a.scri := t.scri
  ext x
  constructor
  · rintro ⟨hx, y, hy, k⟩
    exact ⟨hx, t.subset hx, y, eq.subset hy, (t.chron s k.left_mem k.right_mem).mp k⟩
  · rintro ⟨hx, _, y, hy, k⟩
    exact ⟨hx, y, eq.symm.subset hy,
      (t.chron (f := f) s (Or.inl hx) (Or.inr hy)).mpr k⟩

lemma visible : (a.trim P f).visible = f '' (P ∩ a.seen) := by
  rw [← Bridge.image_seen, t.seen s]
  rfl

variable [GeoAPI]

omit [PushAPI] in
lemma light {p : Tangent N} (hp : p.base ∈ P) (hl : Light a.g p) (hy : y ∈ a.scri) :
    (Ici 0 ⊆ a.g.life P p ∧ Tendsto (a.g.pos P p) atTop (𝓝 y)) ↔
    (Ici 0 ⊆ a.g.life a.P p ∧ Tendsto (a.g.pos a.P p) atTop (𝓝 y)) := by
  constructor
  · rintro ⟨life, tend⟩
    exact ⟨fun _ hu => Lives.mono (life hu) t.subset, tend.congr' ((eventually_ge_atTop 0).mono
      fun _ hu => (Lives.pos_mono (life hu) s.regular t.subset).symm)⟩
  rintro ⟨life, tend⟩
  have ca := (s.regular.causalOn_pos hl.1).mono life
  have maps := Lor.mapsTo_pos.mono_left life
  have stay : MapsTo (a.g.pos a.P p) (Ici 0) P := by
    intro u (hu : 0 ≤ u)
    obtain ⟨v, uv, m⟩ := ((eventually_ge_atTop u).and
      (tend.eventually (eventually_nhdsWithin_iff.mp (t.near y hy)))).exists
    exact t.convex (ca.causal_of_le maps hu Icc_subset_Ici_self)
      (ca.causal_of_le maps uv (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu)))
      (by rwa [Lor.pos_zero]) (m (maps (hu.trans uv)))
  have live : Ici 0 ⊆ a.g.life P p := fun _ hu => Lives.restrict (life hu) s.regular
    (stay.mono_left (by rw [uIcc_of_le hu]; exact Icc_subset_Ici_self))
  exact ⟨live, tend.congr' ((eventually_ge_atTop 0).mono fun _ hu =>
    Lives.pos_mono (live hu) s.regular t.subset)⟩

lemma signal {g' : Lor M'} {R' : Set M'} (reg : g'.Regular 2 R')
    (iso : a.g.IsoEmb g' 2 P R' f) (past : g'.PastSet R' (f '' P))
    (keep : closure (f '' (P ∩ a.seen)) ∩ R' ⊆ f '' P) :
    (a.trim P f).Signal g' R' := by
  have u := t.toTrim.subcollar s.collar
  have eq : (a.trim P f).D \ P = a.D \ a.P := t.scri
  refine {
    collar := u.good s.collar
    reg := s.reg.imp fun _ h => ⟨u.d.trans h.1, h.2⟩
    iso := iso
    past := past
    frame := {s.frame with
      image := s.frame.image.trans eq.symm
      scale_cd := eq.symm ▸ s.frame.scale_cd}
    spacetime := reg
    closure_visible := by rw [t.visible s]; exact keep
    gh := ⟨s.gh.strong.mono u.d, ?_⟩
    reception := ⟨?_, ?_⟩
  }
  · intro K L hk mk hl ml
    have sub : a.h.future a.D K ∩ a.h.past a.D L ⊆ (a.trim P f).D := by
      rintro _ ⟨⟨_, hx, c⟩, _, hz, c'⟩
      exact t.interval s (mk hx) (ml hz) c c'
    exact diamond_restrict_eq sub u.d ▸ s.gh.diamond hk (mk.trans u.d) hl (ml.trans u.d)
  · intro x y z hx hy n k k'
    exact (t.chron s k.left_mem k'.right_mem).mpr (s.reception.push
      (t.subset hx) (u.face hy) n (k.mono u.d) (k'.mono u.d))
  · intro x y hx hy k n
    obtain ⟨p, rfl, hl, l⟩ := s.reception.light (t.subset hx) (u.face hy) (k.mono u.d)
      (mt (t.chron s k.left_mem k.right_mem).mpr n)
    exact ⟨p, rfl, hl, (t.light s hx hl (u.face hy)).mpr l⟩

omit [GeoAPI] in
/-- If necessary move the initial witness x into P and closer to a
point on the ray. The new diamonds are smaller. -/
private lemma thin {γ γ' : ℝ → N} (h : a.Thin γ)
    (e : EqOn γ γ' (Ici 0))
    (m : MapsTo γ' (Ici 0) P) (c : a.h.CausalOn γ' (Ici 0)) :
    (a.trim P f).Thin γ' := by
  obtain ⟨x, _, before, F, bound⟩ := h
  obtain ⟨u, hu, b⟩ := ((eventually_ge_atTop 0).and before).exists
  rw [e hu] at b
  have g := s.regular_h.toGoodOn
  have r := (s.regular_h.of_le (k' := 1) (by decide)).mono t.isOpen t.subset
  obtain ⟨z, kz, kx⟩ := ((r.toGoodOn.frequent_chron (t.isOpen.mem_nhds (m hu))).2.and_eventually
    (b.eventually_right g s.regular.isOpen)).exists
  refine ⟨z, kz.left_mem, (eventually_ge_atTop u).mono (fun _ uv =>
    r.pushUp.left kz (c.causal_of_le m uv (fun _ hi => hu.trans hi.1))), F, ?_⟩
  filter_upwards [eventually_ge_atTop 0, bound] with v hv b w kw kw'
  rw [e hv] at b
  exact b w ((kx.causal g).trans (kw.mono t.subset)) (kw'.mono t.subset)

lemma extra {A W O : Set N} {R' : Set M'} (e : a.Extra R A W)
    (h : a.Protected P f R' A W O) :
    (a.trim P f).Extra R' (A ∩ (P ∪ O)) (W ∩ (P ∪ O)) := by
  have op := t.isOpen.union h.isOpen
  have sub : Subcollar ⟨a.g, a.h, a.Ω, W, A⟩ (W ∩ (P ∪ O)) (A ∩ (P ∪ O)) := {
    inside := fun _ hw => ⟨e.sound.subset hw.1, hw.2⟩
    p := inter_subset_left
    d := inter_subset_left
    full := fun _ ha => ⟨ha.2, ha.1.2⟩
    op := e.sound.regular.isOpen.inter op
    nhds := fun _ ha => inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (op.mem_nhds ha.2))
  }
  have keep : P ⊆ W ∩ (P ∪ O) := fun _ hp => ⟨e.subset (t.subset hp), Or.inl hp⟩
  refine ⟨sub.sound e.sound, keep, ?_, ?_, ?_⟩
  · rintro x hx y ⟨⟨yw, m⟩, n⟩
    have yo := m.resolve_left n
    exact h.escape y ⟨⟨yw, fun yp => n (h.keeps ⟨yp, yo⟩)⟩, yo⟩ x hx
  · rw [t.scri]
    rintro y ⟨hy, n⟩
    refine mem_closure_iff_frequently.mpr (((mem_closure_iff_frequently.mp
      (e.beyond y ⟨sub.face hy, n⟩)).and_eventually (op.eventually_mem hy.1.2)).mono ?_)
    rintro _ ⟨⟨⟨ha, nw⟩, out⟩, hm⟩
    exact ⟨⟨⟨ha, hm⟩, fun hw => nw hw.1⟩, fun c => out (closure_mono t.subset c)⟩
  · intro p l life γ seen
    have eq : EqOn (a.g.pos a.P p) (a.g.pos P p) (Ici 0) :=
      fun _ hu => Lives.pos_mono (life hu) s.regular t.subset
    rw [t.seen s] at seen
    have new : MapsTo (a.g.pos a.P p) (Ici 0) (closure a.seen) :=
      fun _ hu => eq hu ▸ closure_mono inter_subset_right (seen hu)
    rcases e.account p l (fun _ hu => Lives.mono (life hu) t.subset) new with thin|⟨y, hy, tend⟩
    · have ca : a.h.CausalOn (a.g.pos P p) (Ici 0) := by
        rw [← s.same.causalOn]
        exact ((s.regular.mono t.isOpen t.subset).causalOn_pos l.1).mono life
      exact Or.inl (t.thin s thin eq (Lor.mapsTo_pos.mono_left life) ca)
    · have c := isClosed_closure.mem_of_tendsto tend ((eventually_ge_atTop 0).mono fun _ hu => new hu)
      exact Or.inr ⟨y, ⟨⟨hy.1, Or.inr (h.near ⟨hy, c⟩)⟩, fun hw => hy.2 hw.1⟩,
        tend.congr' ((eventually_ge_atTop 0).mono fun _ hu => eq hu)⟩

end Attachment.GoodTrim

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
