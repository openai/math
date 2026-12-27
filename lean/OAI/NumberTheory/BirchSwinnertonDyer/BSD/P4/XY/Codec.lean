module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel.Resonance


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
open _root_.CategoryTheory CategoryTheory Filter P2 Log Bead Scroll P5.Lie Y EvaluationImpl

variable {C : Context} {B : Bead C} {h : ℝ} {V : Primary} {s : Spec}

namespace Peel

variable {P Q : Width} {f : Speck B 1 h}

lemma read_tight (hq : B.roof V ≤ Q) (e : Q infinity = h) (n) (i) :
    pageRead B V Q hq h n i = B.expand V i Q h n := by
  suffices ∀ {P : Width}, P = Q → ∀ le : Q ≤ P,
      pageGo B V hq le ≫ B.expand V i P h n = B.expand V i Q h n from this (atHeight_eq e) _
  rintro P rfl le
  have hr := ((B.book V).rel_go hq le).send
  erw [Functor.go_refl, RepBy.send_id] at hr
  rw [pageGo, ← hr]
  exact Category.id_comp _

lemma read_crop (hq : B.roof V ≤ Q) (height : Q infinity ≤ h) {j k} (le : k ≤ j) (i) :
    pageRead B V Q hq h j i ≫ B.paneCrop h j k = pageRead B V Q hq h k i := by
  rw [pageRead, pageRead, Category.assoc,
    expand_crop _ _ (hq.trans (le_atHeight Q h)) (atHeight_inf height) le i]

theorem Beacon.make (k : Beacon f) {a : (season B).W.T}
    (d : Dock P a) (e : P infinity = h) (b : s.lo ≤ B.lo)
    {X Y : (season B).W.vp} (r : Frame V s.lo a X)
    (p : Y ⟶ X) (sp : IsSplitMono p) (yc : Y.IsConcrete)
    (D : (season B).Run) (fast : Brief D.j) (see : Sees V s.lo D a)
    (z : ∀ n, (Y.raw n).rational ⟶ (B.F V).rational)
    {W : ℕ → Width} (low : ∀ n, Low C s V (W n)) (height : ∀ n, W n infinity ≤ h)
    (u : ∀ n, (s.on C B.x).sec V (W n) ≅ Y.raw n)
    (auth : ∀ n, ((aq (season B)).map p ≫ d.response b r).raw n = z n)
    (reads : ∀ D' : (season B).Run, ∀ n i, (u n).hom ≫ (p ≫ d.read e r D' i).raw n =
      pageRead (s.on C B.x) V (W n) (low n) h (D'.j n) i) :
    ∃ c : Codec V (evaluation f) Y.raw (fun n => (z n).toReal),
      (∀ n i, (u n).hom ≫ c.e n i = pageRead (s.on C B.x) V (W n) (low n) h (g n) i) ∧
      ∀ i, Thin D.j (fun n => c.ℓ n i) := by
  obtain ⟨ℓ,hr,thin⟩ := d.retract e r p sp yc D see (by
    intro n le i
    rw [← cancel_epi (u n).hom, ← Category.assoc, reads]
    exact (read_crop (B := s.on C B.x) (low n) (height n) le i).trans (reads D n i).symm)
  exact ⟨⟨fun n i => (p ≫ d.read e r (long B) i).raw n, ℓ, fast.eventually_le.mono hr,
      fun _ => season_tame yc ((long B).paneVP_concrete h) _,
      k.eval d e b r p yc z auth⟩, reads (long B), thin⟩

theorem Beacon.fixed (k : Beacon f) (b : s.lo ≤ B.lo)
    (hq : Low C s V Q) (large : expense C s V ≤ span Q) (high : Q infinity ≤ h) :
    ∃ c : Codec V (evaluation f) (fun _ => (s.on C B.x).sec V Q)
        (fun _ => (answer b hq B.x).toReal),
      (∀ n, c.e n = pageRead (s.on C B.x) V Q hq h (g n)) ∧
      ∀ i, (C.R.lie dyad).Cheap id (fun n => am (c.ℓ n i)) := by
  let P := atHeight Q h
  have le : Q ≤ P := le_atHeight Q h
  have e := atHeight_inf high
  have hp : Low C s V P := hq.trans le
  let d := Dock.fixed (S := season B) hp.nominal
  let p := textGo (season B) hq le
  obtain ⟨D,fast,short,see⟩ := low_detect B (large.trans (span_mono le))
  have run := k.make d e b (textFrame _ hp) p (textGo_split ..) text_concrete D fast see
    (fun _ => answer b hq B.x) (fun _ => hq) (fun _ => high) (fun _ => Iso.refl _)
  obtain ⟨c,read,thin⟩ := run (fun n =>
    (congrArg (_ ≫ ·) (d.text_answer b hp n)).trans (answer_rise b hq le B.x))
    (fun D n i => (Category.id_comp _).trans
      (congrArg (p.raw n ≫ ·) (d.read_fixed hp e D i n)))
  exact ⟨c,fun n => funext fun i => (Category.id_comp _).symm.trans (read n i),
    fun i => (thin i).cheap short⟩

theorem Beacon.grow (k : Beacon f) (b : s.lo ≤ B.lo)
    (hq : Low C s V Q) (large : expense C s V ≤ span Q) (e : Q infinity = h) :
    let W n := Q + yFee n
    let low n : Low C s V (W n) :=
      hq.trans (le_add_of_nonneg_right (yFee_nonneg n))
    ∃ A : ℕ → Raw C.R.A, ∃ u : ∀ n, (s.on C B.x).sec V (W n) ≅ A n,
    ∃ c : Codec V (evaluation f) A
      (fun n => ((u n).inv.rational ≫ answer b (low n) B.x).toReal),
      (∀ n i, (u n).hom ≫ c.e n i =
        pageRead (s.on C B.x) V (W n) (low n) h (g n) i) ∧
      ∀ i, SubG (C.R.lie dyad) (fun n => am (c.ℓ n i)) := by
  intro W low
  have le (n) : Q ≤ W n := le_add_of_nonneg_right (yFee_nonneg n)
  have high (n) : W n infinity = h := by simp [W,e]
  let d := High.dock B hq.nominal
  obtain ⟨⟨X,xc,⟨r⟩⟩,D,fast,see⟩ := High.page B large
  let eq := High.finds B Q
  let u n := r.point (eq n) (low n)
  have run := k.make d e b r (𝟙 X) (by infer_instance) xc D fast see
    (fun n => (u n).inv.rational ≫ answer b (low n) B.x)
    low (fun n => (high n).le) u
  simp only [Category.id_comp] at run
  obtain ⟨c,read,thin⟩ := run (fun n => by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact d.point_answer b r (eq n) (low n))
    (fun D n i => by
      rw [read_tight _ (high n)]
      exact d.point_read e r (eq n) (low n) (le n) (high n) D i)
  exact ⟨_,u,c,read,fun i => (thin i).subG fast⟩

def reserve (B : Bead C) (s : Spec) (V : Primary) : Width :=
  eaves C B.toSpec (plus V s.lo) ⊔ Finsupp.single infinity (expense C s V)

theorem Beacon.supplies (k : Beacon f) (b : s.lo ≤ B.lo) (V : Primary) :
    Codecs V s (reserve B s V) (evaluation f) := by
  have large (Q : Width) (hq : reserve B s V ≤ Q) : expense C s V ≤ span Q := by
    have z := span_mono (le_sup_right.trans hq)
    rwa [span_single] at z
  constructor
  · intro Q hq reserve high
    change Low C s V Q at hq
    obtain ⟨c,read,cheap⟩ := k.fixed b hq (large Q reserve) high
    have := answer_split b hq (le_sup_left.trans reserve) B.x
    exact ⟨_,c,by unfold Proj.Hom.toReal; infer_instance,read,cheap⟩
  · intro Q hq reserve e
    obtain ⟨A,u,c,read,small⟩ := k.grow b hq (large Q reserve) e
    exact ⟨A,_,c,fun n => ⟨u n,read n⟩,small⟩

end Peel

open Peel in
public theorem codecs (B : Bead C) (s : Spec) (hs : s.lo ≤ B.lo) :
    ∃ u : Primary → Width, ∀ᶠ h in atTop, ∃ v : B.Evaluation 1 h,
      v.Good ∧ ∀ V, Codecs V s (u V) v := by
  refine ⟨reserve B s,?_⟩
  filter_upwards [eventually_ge_atTop C.R.b] with h high
  obtain ⟨f,good,k⟩ := available_clear B 1 high
  exact ⟨_, good, Beacon.supplies k hs⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
