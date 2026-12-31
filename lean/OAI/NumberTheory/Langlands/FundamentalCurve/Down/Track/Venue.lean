module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Track.Theater
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Mirror
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds

/-! Compatibility of the track-to-boat functor. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Track

open scoped Ac
open ArithmeticIntersections Arith Spindle

variable {I : Type} {U : UFrame I} {R T L : Arith} {m : Map T L}
variable [Serre.Available.{0}]
variable {l : ALim U (fun _ => R) m}
section Raw
variable {X Y : Raw U R}

section Boat
variable (x : Boat l X) (y : Boat l Y)

theorem form_plus :
    (x.plus y).form = (x.form.bip y.form).reframe (l.under.bipIso ..).symm := by
  unfold Boat.form
  rw [← m.form_bundle, ← m.form_bundle, ← m.form_bundle]
  change (m.form (x.B.bip y.B).form).reframe
    ((m.g.bipIso ..).trans ((bip.iso x.e y.e).trans _)) = _
  rw [← Bundle.bip_form, Form.reframe_trans, m.form_bip,
    Form.reframe_trans, Form.bip_reframe]

theorem form_tensor :
    (x.tensor y).form = (x.form.tensor y.form).reframe (l.under.mul ..) := by
  unfold Boat.form
  rw [← m.form_bundle, ← m.form_bundle, ← m.form_bundle]
  change (m.form (x.B.tensor y.B).form).reframe
    ((m.gT.mul ..).symm.trans ((x.e.tensor y.e).trans _)) = _
  rw [← Bundle.tensor_form, m.form_tensor, Form.tensor_reframe,
    ← Form.reframe_trans, ← Form.reframe_trans]
  apply congrArg
  apply IsoA.ext
  change (m.gT.mul ..).hom ≫ₐ (m.gT.mul ..).inv ≫ₐ _ = _
  rw [IsoA.hom_inv_seq]

theorem form_integral (f : Mor X Y) :
    x.form.Integral y.form (l.under.map f) ↔ ∃ g, x.Threads y f g := by
  rw [Boat.form, Boat.form, Bundle.reframe_form, Bundle.reframe_form, Bundle.integral_form]
  have surj : Function.Surjective (fun g : Mor x.B.obj y.B.obj => m.c.map g) :=
    fun _ => l.same.full _
  refine surj.exists.trans (exists_congr ?_)
  intro g
  rw [Bundle.map_reframe, m.bundle_map, ← x.e.hom_epic.cancel, IsoA.hom_inv_seq]
  rfl

end Boat

variable (r : Track l) (x : Cam r.g X) (y : Cam r.g Y)

theorem boat_surjective (b : Boat l X) : ∃ x, r.boat x = b := by
  rcases b with ⟨B,e⟩
  have h := l.under_isEquiv
  let k := r.cycle.app B.gen
  let i := h.full.preimageIso h.faithful (k.symm.trans e)
  refine ⟨⟨B,⟨i⟩⟩, congrArg (Boat.mk B) ?_⟩
  change k.trans (l.under.iso i) = e
  rw [h.full.iso_preimageIso]
  apply IsoA.ext
  exact k.hom_inv_seq _

theorem boat_covers (K) : (r.boat x).Covers (x.lens.cut K) K := by
  change ((r.cycle.app _).hom ≫ₐ l.under.map x.lens.i.hom).push
    (m.gT.sub K) = l.under.sub (x.lens.i.hom.push (r.g.sub K))
  rw [Mor.seq_push, r.cycle.push_sub, l.under_exact.sub_push,
    ← r.tight.exact.seq_sub]; rfl

private theorem send_e (f : Mor x.bundle.gen y.bundle.gen) :
    m.gT.map f ≫ₐ (r.boat y).e.hom =
      (r.boat x).e.hom ≫ₐ l.under.map (x.lens.send y.lens f) := by
  change _ ≫ₐ (r.cycle.app _).hom ≫ₐ l.under.map y.lens.i.hom =
    ((r.cycle.app _).hom ≫ₐ l.under.map x.lens.i.hom) ≫ₐ _
  erw [← Mor.seq_assoc, r.cycle.natural f, Mor.seq_assoc, Mor.seq_assoc,
    ← l.under.map_seq x.lens.i.hom, x.lens.commute, l.under.map_seq]
  rfl

theorem threads_iff (f : Mor X Y) (g) :
    (r.boat x).Threads (r.boat y) f g ↔ x.send y g = f := by
  change m.gT.map (x.bundle.map y.bundle g) ≫ₐ _ = _ ↔ _
  rw [r.send_e, (r.boat x).e.hom_epic.cancel]
  exact ⟨fun h => l.under_isEquiv.faithful h, congrArg l.under.map⟩

theorem boat_plus_e :
    (r.boat (x.plus y)).e = ((r.boat x).plus (r.boat y)).e := by
  apply IsoA.ext
  rw [← (l.under.bipIso X Y).hom_monic.cancel]
  change _ = ((m.gT.bipIso ..).hom ≫ₐ
    bip.map (r.boat x).e.hom (r.boat y).e.hom ≫ₐ (l.under.bipIso X Y).inv) ≫ₐ _
  rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  apply bip.ext_in
  · simp
    exact (x.lens.send_fst y.lens ▸ r.send_e (x.plus y) x bip.fst).symm
  · simp
    exact (x.lens.send_snd y.lens ▸ r.send_e (x.plus y) y bip.snd).symm

theorem boat_tensor_e :
    (r.boat (x.tensor y)).e = ((r.boat x).tensor (r.boat y)).e := by
  apply IsoA.ext
  let A := T.gen x.obj
  let B := T.gen y.obj
  change (r.cycle.app (A ⊗ₒ B)).hom ≫ₐ
    l.under.map ((r.g.mul A B).inv ≫ₐ x.lens.i.hom ⊗ₐ y.lens.i.hom) =
    (m.gT.mul A B).inv ≫ₐ
      ((r.cycle.app A).hom ≫ₐ l.under.map x.lens.i.hom) ⊗ₐ
        ((r.cycle.app B).hom ≫ₐ l.under.map y.lens.i.hom) ≫ₐ (l.under.mul X Y).hom
  rw [← IsoA.hom_seq_eq_iff, ← Mor.seq_assoc, r.cycle.mul, ← tMap_seq_tMap,
    Mor.seq_assoc, Mor.seq_assoc, l.under.mul_nat]
  change _ ≫ₐ ((l.under.mul ..).hom ≫ₐ l.under.map (r.g.mul A B).hom) ≫ₐ _ = _
  rw [Mor.seq_assoc, ← l.under.map_seq, IsoA.hom_inv_seq]

theorem boat_plus :
    r.boat (x.plus y) = (r.boat x).plus (r.boat y) :=
  congrArg (Boat.mk _) (r.boat_plus_e ..)

theorem boat_tensor :
    r.boat (x.tensor y) = (r.boat x).tensor (r.boat y) :=
  congrArg (Boat.mk _) (r.boat_tensor_e ..)

end Raw

variable {r : Track l}
variable [R.NeutralTensor]
variable {H : Type} [Group H] {D : R.wires.SubRightAct (TimeGroup H)}
variable {v : Place R} {p : House l D v}
variable (hp : p.Valid) (law : Law U D)
variable {X Y : Clear U R} {a : Port D X} {b : Port D Y} {x : r.Visit X} {y : r.Visit Y}

theorem plays_iff (f : Mor X Y) :
    Plays x y f ↔
      (r.boat x).form.Integral (r.boat y).form (l.under.map ((amber U R).map f)) := by
  simp only [form_integral, threads_iff, Plays]
  rfl

include hp law

theorem plays_iff_le (hx : r.Fit p a x) (hy : r.Fit p b y) (fee : a.c = b.c)
    (f : Mor X Y) :
    Plays x y f ↔ a.d ⊤ ≤ (a.plus b).d (((amber U R).map f).graph) := by
  rw [plays_iff, hx.2, hy.2, hp.graph_iff law hx.1 hy.1 fee]

private theorem graph_finite (hx : r.Fit p a x) (hy : r.Fit p b y) (fee : a.c = b.c)
    {f : Mor X Y} (h : Plays x y f) :
    (a.plus b).d (((amber U R).map f).graph) ≠ ⊥ := by
  rw [plays_iff_le hp law hx hy fee, hp.total hx.1] at h
  exact (lt_of_lt_of_le (EReal.bot_lt_coe _) h).ne'

theorem Fit.plus (hx : r.Fit p a x) (hy : r.Fit p b y) (fee : a.c = b.c) :
    r.Fit p (a.plus b) (x.plus y) := by
  refine ⟨law.plus hx.1 hy.1 fee, ?_⟩
  rw [hp.plus a b hx.1 hy.1 fee, ← hx.2, ← hy.2, ← form_plus, ← boat_plus]

private theorem fit_tensor (hx : r.Fit p a x) (hy : r.Fit p b y) :
    r.Fit p (a.tensor b) (x.tensor y) := by
  refine ⟨law.tensor hx.1 hy.1, ?_⟩
  rw [hp.tensor a b hx.1 hy.1, ← hx.2, ← hy.2, ← form_tensor, ← boat_tensor]

theorem venue : r.Venue p where
  has a ha := by
    obtain ⟨b,h⟩ := hp.has a ha
    obtain ⟨x,rfl⟩ := r.boat_surjective b
    exact ⟨x,h⟩
  tensor := fit_tensor hp law
  lawn {X} {x} h K W he := by
    obtain ⟨Z,hZ⟩ := (clearCut_iff _).mp ⟨K,rfl⟩
    refine ⟨Z,(hp.lawn_tensor_cut h h _ _).mpr ?_⟩
    unfold Boat.Covers
    erw [hZ, ← he, ← boat_tensor_e]
    exact r.boat_covers _ _
  lift a b f h := by
    obtain ⟨x,y,hx,hy,h⟩ := h
    obtain ⟨u,hu⟩ := hp.relation a.a b.a a.valid b.valid a.fee b.fee _
      ⟨_,amber_graph f⟩ (graph_finite hp law hx hy (a.fee.trans b.fee.symm) h)
    exact ⟨u,fun hz _ _ hx hy g hg => hu hz hx hy g ((r.threads_iff ..).mpr hg)⟩
  spotlight {_} {_} {_} a {z} k f h := by
    obtain ⟨x,hx,h⟩ := h
    have hf := fit_tensor hp law hx k
    obtain ⟨u,hu⟩ := hp.spectator a.a a.a a.valid a.valid a.fee a.fee _
      ⟨_,amber_graph f⟩ (graph_finite hp law hf hf rfl h)
    refine ⟨u,?_⟩
    intro ζ hz x hx g hg
    refine hu hz hx hx k k g ?_
    unfold Boat.Threads
    rw [← boat_tensor_e]
    exact (r.threads_iff ..).mpr hg

end OAI.NumberTheory.Langlands.FundamentalCurve.Down.Track
