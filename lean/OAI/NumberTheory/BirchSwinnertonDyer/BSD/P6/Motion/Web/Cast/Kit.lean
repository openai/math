module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Arena
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open _root_.CategoryTheory CategoryTheory P3.Vol Ban Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]
variable {I K D : Type} {W : Ban ℝ P}
variable {A : Base W I} {X Y Z : A.FCat D}

namespace Web

namespace Cast

variable {G : Web P D} (d : G.Cast W)
variable {s z : I → Log.Shape}

/-- Mask action as a family of slice operators. -/
def bar (hs : A.Static s) :
    G.Arrow (A.staticObj D hs) (A.staticObj D hs) :=
  fun x => diag (s x.1) (d.m x.2)

lemma bar_wt (hs : A.Static s) : G.wt A.u 0 (d.bar hs) := by
  unfold bar diag wt
  apply ScaledWeight.sum ((G.fee_poly A.u).trans ((mSize_iff.mp hs).comp Prod.fst))
  let t (y : Σ x : I × G.E, s x.1) := y.1.2
  have h := (d.tame.reindex t).mono (v := G.fee A.u ∘ Sigma.fst) (by
    unfold fee t Function.comp
    apply (Poly.refl _).of_le
    intro y
    simpa using ((le_add_of_nonneg_left (abs_nonneg (A.u y.1.1))).trans
      (le_abs_self (_ + (G.J y.1.2 : ℝ)))))
  refine h.of_ocost_le ?_
  rintro ⟨x,j⟩ k
  rw [←show 0+(k+0) = k by simp]
  refine (ocost_comp ..).trans ((add_le_add le_rfl (ocost_comp ..)).trans ?_)
  simp [t]

lemma bar_shaft (hs : A.Static s) (hz : A.Static z)
    (f : A.staticObj D hs ⟶ A.staticObj D hz) (h : IsShaft f) :
    G.post (d.bar hs) (run f) = G.pre (run f) (d.bar hz) := by
  funext x
  exact diag_scalar _ _ _ (fun i j => by
    obtain ⟨c,hc⟩ := h x.1 i j
    exact ⟨c,hc _,hc _⟩)

@[instance_reducible]
def ambientCoil (A : Base W I) : Coil D A where
  bm := G.ambient A
  gen hs := G.mark (d.bar hs)
  shaft hs hz f h := by
    rw [Bimod.Equivar, Bimod.Square,pre_mark,post_mark,d.bar_shaft hs hz f h]

abbrev coil (A : Base W I) := (d.ambientCoil A).span

/-- Realization of a rod as an actual family. -/
def wave (a : Rod X Y) : G.Arrow X Y :=
  G.post (G.pre (run a.f) (d.bar a.hs)) (run a.g)

lemma wave_wt (a : Rod X Y) : G.wt A.u 0 (d.wave a) :=
  ((d.bar_wt a.hs).pre (run_wt _)).post (run_wt _)

lemma wave_mark (a : Rod X Y) : G.mark (d.wave a) = ((d.coil A).run a).val := rfl

lemma run_eq (a b : Rod X Y) :
    (d.coil A).run a = (d.coil A).run b ↔ G.mark (d.wave a) = G.mark (d.wave b) :=
  Subtype.ext_iff

lemma wave_pull {B : Base W K} {r : K → I} (h : A.Change r B) (a : Rod X Y) :
    d.wave (a.pull h) = G.bring h (d.wave a) := rfl

@[instance_reducible]
def rig : Rig W D where
  c A := d.coil A
  gen A := (d.ambientCoil A).generates
  pull h _ _ a b := by
    rw [run_eq, run_eq, wave_pull, wave_pull]
    exact G.bring_eq h _ _
  precise A := {
    pre := by
      intro X Y Z f g h a
      obtain ⟨a,rfl⟩ := (d.ambientCoil A).generates a
      exact Subtype.ext (G.pre_rel h _ (d.wave_wt a))
    post := by
      intro X Y Z f g h a
      obtain ⟨a,rfl⟩ := (d.ambientCoil A).generates a
      exact Subtype.ext (G.post_rel h _ (d.wave_wt a))
  }
  reflect h _ _ a b := by
    rw [run_eq, run_eq, wave_pull, wave_pull]
    exact G.reflect h _ _
  detect β _ hβ _ _ a b p id eq := by
    rw [Coil.run_pre, Coil.run_pre] at eq
    have h := congrArg Subtype.val eq
    change (G.ambient _).pre p (G.mark (d.wave _)) =
      (G.ambient _).pre p (G.mark (d.wave _)) at h
    rw [wave_pull,wave_pull] at h
    rw [run_eq]
    exact G.detect β hβ _ _ p id h

/-- Web kit. -/
abbrev kit := d.rig.kit

/-- Operator represents an edge arrow in ambient quotient. -/
def Speaks (a : (d.kit.raw A).Hom X Y) (f : G.Arrow X Y) : Prop :=
  G.mark f = a.val

lemma speaks_mask (hs : A.Static s) : d.Speaks (d.kit.mask A hs) (d.bar hs) := rfl

lemma speaks_wave (a : Rod X Y) : d.Speaks ((d.coil A).run a) (d.wave a) := rfl

lemma speaks (a : (d.kit.raw A).Hom X Y) :
    ∃ f, G.wt A.u 0 f ∧ d.Speaks a f := by
  obtain ⟨a,rfl⟩ := d.rig.gen A a
  exact ⟨_,d.wave_wt a,d.speaks_wave a⟩

namespace Speaks
variable {d} {a : (d.kit.raw A).Hom X Y} {f : G.Arrow X Y}

lemma pre (h : d.Speaks a f) (p : Z ⟶ X) :
    d.Speaks ((d.kit.raw A).pre p a) (G.pre (run p) f) :=
  congrArg ((G.ambient A).pre p) h

lemma post (h : d.Speaks a f) (p : Y ⟶ Z) :
    d.Speaks ((d.kit.raw A).post a p) (G.post f (run p)) :=
  congrArg (fun k => (G.ambient A).post k p) h

lemma add {b g} (h : d.Speaks a f) (k : d.Speaks b g) :
    d.Speaks (a+b) (f+g) :=
  (map_add G.mark _ _).trans (congrArg₂ (· + ·) h k)

lemma zero_iff (h : d.Speaks a f) : a = 0 ↔ G.Quiet A.u (rate A) f := by
  rw [Subtype.ext_iff, ←h, ←mark_zero]
  rfl

lemma eq_iff {b g} (h : d.Speaks a f) (k : d.Speaks b g) :
    a = b ↔ G.Quiet A.u (rate A) (f-g) := by
  rw [Subtype.ext_iff, ←h, ←k, mark_eq]

lemma square_iff {L : A.FCat D} {b : (d.kit.raw A).Hom Z L} {g}
    (h : d.Speaks a f) (k : d.Speaks b g) (p : X ⟶ Z) (q : Y ⟶ L) :
    (d.kit.raw A).Square a b p q ↔ G.Quiet A.u (rate A) (G.defect f g (run p) (run q)) :=
  (h.post q).eq_iff (k.pre p)

lemma ambient_iff {L : A.FCat D} {b : (d.kit.raw A).Hom Z L} {g}
    (h : d.Speaks a f) (k : d.Speaks b g) (p : X ⟶ Z) (q : Y ⟶ L) :
    (d.kit.raw A).Square a b p q ↔ (G.ambient A).Square (G.mark f) (G.mark g) p q := by
  rw [h.square_iff k,G.square_mark]

lemma pull {B : Base W K} {r : K → I} (h : d.Speaks a f) (p : A.Change r B) :
    d.Speaks ((d.kit.pullRaw p).edge a) (G.bring p f) := by
  obtain ⟨a,rfl⟩ := d.rig.gen A a
  rw [d.rig.pull_run]
  have hh : G.mark f = G.mark (d.wave a) := h
  unfold Cast.Speaks
  refine Eq.trans ?_ (d.wave_mark (a.pull p))
  rw [wave_pull]
  exact G.bring_eq p _ _ hh

end Speaks

lemma sums : d.kit.Sums where
  raw β _ hβ X Y X' Y' a b f f' g g' hf hf' sq := by
    obtain ⟨u,wu,hu⟩ := d.speaks a
    obtain ⟨v,wv,hv⟩ := d.speaks b
    exact (hu.ambient_iff hv ..).mpr (G.square_batch β hβ _ _ wu wv hf hf'
      (((hu.pull _).ambient_iff (hv.pull _) ..).mp sq))

end Cast
end Web
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
