module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Imprint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Glaze.Dew
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TintsAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Rudder

/-!
# Unary operations

* `red`, `step`: precision change and platform extension at zero
  leg twist, on viewer readings of tinted unary operations;
* unary masks on scalar slots, hence joint-mask coherences there;
* raw columns (before specializing to period columns):
  coherent and spanning;
* hence coherence for masks on all slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta.Buff

open _root_.CategoryTheory CategoryTheory Log P2 P4 SharedCat

variable {s : Setting}
variable {P Q : Platform s} {m n : ℕ}

abbrev r (P : Platform s) (n : ℕ) : Radio s := ⟨P,n⟩
abbrev y (P : Platform s) (n : ℕ) := (r P n).y
abbrev test (P : Platform s) (n : ℕ) := (r P n).p
abbrev moor (P : Platform s) (n : ℕ) (ps : P.Cuts) (x) :=
  (y P n).Moored ((r P n).cuts ps) x
abbrev move {P : Platform s} (w : P.Word) (ps : P.Cuts) (n : ℕ) :=
  (r P n).slot 1 ps ⟶ (r P n).slot w ps

section

variable {w : P.Word} {ps : P.Cuts} {qs : Q.Cuts} {A B : Dress s.C}
    {x : P.W.I} (a : P.Medal 1 ps A) (b : P.Medal w ps B) (l : moor P n ps x)
    {f : move w ps n}

private abbrev heard (a : P.Medal 1 ps A) (b : P.Medal w ps B) (f : move w ps n) :=
  (a.chart (test P n)).peer (b.chart (test P n)) ((Γmap f).app (r P n).t)

include l in
private lemma red (h : m ≤ n) {M} (hf : (y P n).Tints x f M)
    (l' : moor P m ps x) {g : move w ps m} (hg : (y P m).Tints x g M) :
    (heard a b g).matrix =
      (heard a b f).matrix.map (s.R.red (pow_dvd_pow _ h)) := by
  refine WX.Box.Film.peer_red (test P n) _ _ h ?_
  suffices k :
      (a.solid.redSlot (test P n) h).NatRel (b.solid.redSlot (test P n) h)
        f g from k.comm _
  exact (y P n).tints_red h
    (a.solid.regSense _) (a.solid.red_descends ..) (b.solid.red_descends ..)
    (a.solid.regSense (test P m))
    (b.solid.regSense _) (b.solid.regSense (test P m)) l l' hf hg

variable (e : Q.W.Extends Q.i P.W P.i)

private lemma matched {X : Dress s.C} {x : P.W.Box} {y : Q.W.Box}
    (a : x.Film P.i X) (b : y.Film Q.i X) :
    e.step.MatchBox x y :=
  e.step.matchBox_of_addr Q.i Q.one (a.sees.addr.trans b.sees.addr.symm)

include l in
private lemma step {M} (hf : (y P n).Tints x f M)
    (a' : Q.Medal 1 qs A) (b' : Q.Medal (w.reaxis e.step.e) qs B)
    (l' : moor Q n qs (e.step.e x)) {g : move (w.reaxis e.step.e) qs n}
    (hg : (y Q n).Tints (e.step.e x) g M) :
    heard a b f = heard a' b' g := by
  let u := matched e a a'
  let v := matched e b b'
  refine Glaze.steps_peer _ (test Q n) u v _ _ _ _ (Glaze.playback ?_ _)
  exact (y P n).tints_grow e.step.e (e.step.probe_sub (test Q n))
    (a.solid.regSense (test P n))
    (e.step.descends_probe a.solid a'.solid u.toMatchTray (test Q n))
    (e.step.descends_probe b.solid b'.solid v.toMatchTray (test Q n))
    (a'.solid.regSense (test Q n))
    (b.solid.regSense (test P n)) (b'.solid.regSense (test Q n))
    l l' hf hg

end

variable {X : Scene s} (D : Blank X .stripe) (h : P.Has X.face)
  (k : Q.Has X.face) (e : Q.W.Extends Q.i P.W P.i)

include h k in
lemma tag_eq {i} (m : i ∈ X.face) : e.step.e (P.a i) = Q.a i := by
  apply Q.k.injective
  change e.step.e.trans (Q.W.k Q.i) (P.a i) = _
  rw [e.step.e_trans]
  exact (h.ka m).trans (k.ka m).symm

lemma moor_axis (n) {i} (m : i ∈ X.face) (h : P.Has X.face) :
    moor P n (P.cuts X) (P.a i) :=
  (X.flood (r P n) h m).moored

/-! ## Joint scalar masks -/

abbrev haze (n) := ((r P n).mist h D).cut

section
variable (j : X.face) {u : Set (P3.Phase s.p)} (t : MeasurableSet u)

include t

private lemma ringlet (n) :
    haze D h n (Glaze.strip j u) =
      heard (D.medal h) (D.medal h)
        ((y P n).brume 1 (moor_axis n j.prop h) (Glaze.indicator u)) := by
  let b := (r P n).hears h D
  exact congrArg (b.hear b)
    (Glaze.stripe _ ((r P n).lit h D.fits) (r P n).t_leg j t)

lemma unary_red (l : m ≤ n) :
    (haze D h m (Glaze.strip j u)).matrix =
      (haze D h n (Glaze.strip j u)).matrix.map (s.R.red (pow_dvd_pow _ l)) := by
  rw [ringlet D h j t, ringlet D h j t]
  exact red _ _ (moor_axis n j.prop h) l .brume (moor_axis m j.prop h) .brume

include e in
lemma unary_step (n) :
    haze D h n (Glaze.strip j u) = haze D k n (Glaze.strip j u) := by
  rw [ringlet D h j t, ringlet D k j t]
  refine step _ _ (moor_axis n j.prop h) e .brume _ _ ?_ ?_
  · rw [tag_eq h k e j.prop]
    exact moor_axis n j.prop k
  · rw [tag_eq h k e j.prop]
    exact .brume

end

lemma counted (n) :
    Glaze.Counted (fun u => (Glaze.eval (test P n)).map (haze D h n u)) :=
  Glaze.peer_counted (test P n) ((r P n).hears h D).viewer _
    (Glaze.counted _ ((r P n).lit h D.fits) (r P n).t_leg
      ((D.medal h).solid.regSense (test P n)))

lemma haze_sync {u} (t : MeasurableSet u) :
    s.Sync (fun n => haze D h n u) := by
  intro m n l
  exact Glaze.reduction (pow_dvd_pow _ l) (haze D h n) (haze D h m)
    (counted D h n) (counted D h m)
    (fun j _ v => unary_red D h j v l) _ t

include e in
lemma haze_step (n) {u} (t : MeasurableSet u) :
    haze D h n u = haze D k n u :=
  Glaze.equal _ _ (counted D h n) (counted D k n)
    (fun j _ v => unary_step D h k e j v n) _ t

open _root_.MeasureTheory MeasureTheory in
lemma haze_null (n) {u} (t : MeasurableSet u) (z : volume u = 0) :
    haze D h n u = 0 := by
  let b := (r P n).hears h D
  exact (congrArg (b.hear b)
    (Glaze.null _ ((r P n).lit h D.fits) (r P n).t_leg t z)).trans (map_zero _)

/-! ## Columns -/

variable {i c : ℝ} (B : Blank X (.lead i c)) (v : s.Y.obj.ι → Mist s.p)

/-- Column reading, before specializing to the period column. -/
abbrev wash (n) :=
  ((r P n).hears h D).hear ((r P n).hears h B)
    (((y P n).reel.beam _ s.Y (P.a i) c v).app (r P n).t)

private lemma wash_eq (n) :
    wash D h B v n =
      heard (D.medal h) (B.medal h) ((y P n).reel.beam _ s.Y (P.a i) c v) := rfl

lemma wash_sync :
    s.Sync (wash D h B v) := by
  intro m n l
  have a := moor_axis n B.mem h
  have b := moor_axis m B.mem h
  rw [wash_eq, wash_eq, Sense.beam_puff _ a, Sense.beam_puff _ b]
  exact red _ _ a l ((y P n).tints_puff ..) b ((y P m).tints_puff ..)

include e in
lemma wash_step (n) :
    wash D h B v n = wash D k B v n := by
  rw [wash_eq, wash_eq]
  suffices ∀ x, e.step.e (P.a i) = x → ∀ (b : Q.Medal (s.ink x c) (Q.cuts X) B.dress),
      moor Q n (Q.cuts X) x →
      heard (D.medal h) (B.medal h) ((y P n).reel.beam _ s.Y (P.a i) c v) =
        heard (D.medal k) b ((y Q n).reel.beam _ s.Y x c v) from
    this (Q.a i) (tag_eq h k e B.mem) (B.medal k) (moor_axis n B.mem k)
  rintro _ rfl b l
  have a := moor_axis n B.mem h
  rw [Sense.beam_puff _ a, Sense.beam_puff _ l]
  exact step _ _ a e ((y P n).tints_puff ..) _ b l ((y Q n).tints_puff ..)

lemma wash_twine (n) :
    ((r P n).mist h D).Twine ((r P n).mist h B) (wash D h B v n) := by
  intro u t
  unfold Radio.mist wash
  rw [←Radio.Scope.hear_comp, ←Radio.Scope.hear_comp]
  exact congrArg _ ((y P n).reel.twine_beam (moor_axis n B.mem h) s.Y c v
    ((r P n).lit h D.fits) (r P n).t_leg t)

/-- The raw columns span already (unlike columns of the
crystalline comparison). -/
lemma wash_ext (n) {f g : ((r P n).raw.obj B.raw ⟶ (r P n).raw.obj B.raw)}
    (eq : ∀ v, wash D h B v n ≫ f = wash D h B v n ≫ g) : f = g := by
  let mat : Matrix s.Y.obj.ι s.Y.obj.ι (Mist s.p) := 1
  have t : Surf.Turns (Mist.z s.p ^ X.voltage) ((1:ℕ) : Mist s.p) mat mat := by
    intro i j
    simp [mat]
  obtain ⟨row, -, l⟩ := ((y P n).reel.pan_beam (X.flood (r P n) h B.mem) s.Y c t t).map
    ((evaluation _ _).obj (r P n).t)
  have id : ∑ j, ((r P n).hears h B).hear ((r P n).hears h D) (row j)
      ≫ wash D h B (mat.col j) n = 𝟙 _ := by
    rw [one_smul] at l
    simp only [wash, ← Radio.Scope.hear_comp, ←map_sum]
    exact (congrArg _ l).trans (Radio.Scope.hear_id _)
  rw [← Category.id_comp f, ←Category.id_comp g, ←id]
  simp only [Preadditive.sum_comp, Category.assoc, eq]

lemma glint_step (e : Q.W.Extends Q.i P.W P.i)
    (n) {w} (g : X.Clear c w) :
    (r P n).glint h D B w = (r Q n).glint k D B w := by
  obtain ⟨u,l⟩ := g
  rw [Radio.glint, Radio.glint, Radio.beam, Radio.beam,
    Sense.flash_eq _ (X.flood (r P n) h B.mem) l,
    Sense.flash_eq _ (X.flood (r Q n) k B.mem) l]
  exact wash_step D h k e B u n

lemma glint_sync {w} (g : X.Clear c w) :
    s.Sync (fun n => (r P n).glint h D B w) := by
  obtain ⟨u,l⟩ := g
  have eq (n) : (r P n).glint h D B w = wash D h B u n := by
    rw [Radio.glint, Radio.beam,
      Sense.flash_eq _ (X.flood (r P n) h B.mem) l]
  simp only [eq]
  intro m n e
  exact wash_sync D h B u e

end BSD.P5.Delta.Buff

/-! ## Coherence -/

namespace BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P2 P3 Stars P4 SharedCat Filter _root_.MeasureTheory MeasureTheory

variable {s : Setting} {X Y : Scene s} {q : Motif} {i c : ℝ}

namespace Buff

section

open Log

variable {R S T : Type} [Ring R] [Ring S] [Ring T]
variable {φ : R →+* S} {ψ : S →+* T} {ρ : R →+* T}

private abbrev span {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (X Y : Raw R) :=
  (Raw.baseChange φ).obj X ⟶ (Raw.baseChange φ).obj Y

private lemma transfer {I : Type} (h : ψ.comp φ = ρ) {X Y : Raw R}
    {c : I → span φ X Y} {c' : I → span ρ X Y}
    {a : span φ X X} {a' : span ρ X X}
    {b : span φ Y Y} {b' : span ρ Y Y}
    (k : ∀ i, (c' i).matrix = (c i).matrix.map ψ)
    (m : a'.matrix = a.matrix.map ψ)
    (l : ∀ i, a ≫ c i = c i ≫ b) (l' : ∀ i, a' ≫ c' i = c' i ≫ b')
    (w : ∀ f g : span ρ Y Y, (∀ i, c' i ≫ f = c' i ≫ g) → f = g) :
    b'.matrix = b.matrix.map ψ := by
  subst ρ
  let F := Raw.baseChange ψ
  have ha : a' = F.map a := Proj.Hom.ext_matrix m
  have hc i : c' i = F.map (c i) := Proj.Hom.ext_matrix (k i)
  suffices b' = F.map b from congrArg _ this
  apply w
  intro i
  rw [← l' i, ha, hc i]
  exact (F.map_comp ..).symm.trans ((congrArg F.map (l i)).trans (F.map_comp ..))

end

section

variable {P Q : Platform s} (h : P.Has X.face) (k : Q.Has X.face)
  (A : Blank X q) {u : Set (s.Range X.face)} (t : MeasurableSet u)
include t

lemma mist_sync :
    s.Sync (fun n => ((r P n).mist h A).cut u) := by
  intro m n l
  cases q with
  | stripe => exact haze_sync A h t l
  | lead i c =>
    exact transfer (RingHom.ext fun _ => s.R.red_reduce ..)
      (fun v => wash_sync X.stripe h A v l)
      (haze_sync X.stripe h t l)
      (fun v => wash_twine X.stripe h A v n t)
      (fun v => wash_twine X.stripe h A v m t)
      (fun _ _ => wash_ext X.stripe h A m)

lemma mist_null (z : volume u = 0) (n) :
    ((r P n).mist h A).cut u = 0 := by
  cases q with
  | stripe => exact haze_null A h n t z
  | lead =>
    have nu : ((r P n).mist h X.stripe).cut u = 0 := haze_null X.stripe h n t z
    refine wash_ext X.stripe h A n fun v => ?_
    rw [← wash_twine X.stripe h A v n t, nu, Limits.zero_comp, Limits.comp_zero]

lemma mist_step (e : Q.W.Extends Q.i P.W P.i) (n) :
    ((r P n).mist h A).cut u = ((r Q n).mist k A).cut u := by
  cases q with
  | stripe => exact haze_step A h k e n t
  | lead =>
    refine wash_ext X.stripe h A n fun v => ?_
    rw [← wash_twine X.stripe h A v n t, wash_step _ _ k e,
      ← wash_twine X.stripe k A v n t]
    exact congrArg (· ≫ _) (haze_step X.stripe h k e n t)

end

variable (A : Blank X q)

lemma gives_spray (r : Radio s) (h : r.P.Has X.face) {U} (u : MeasurableSet U) :
    (r.hears h A).Gives (r.hears h A)
      ((r.screen h q r.t).cut (s.event _ U)) ((A.spray r.n).cut U) :=
  (mist_step X.has_table h A (s.expandMeas _ u) h.covers.basis r.n).symm

lemma spray_sync {U} (u : MeasurableSet U) :
    s.Sync (fun n => (A.spray n).cut U) := by
  intro m n l
  exact mist_sync X.has_table A (s.expandMeas _ u) l

lemma spray_null {U} (u : MeasurableSet U) (h : volume (s.event X.face U) = 0) (n) :
    (A.spray n).cut U = 0 :=
  mist_null X.has_table A (s.expandMeas _ u) h n

variable (D : Blank X .stripe) (B : Blank X (.lead i c))

lemma gives_beam (r : Radio s) (h : r.P.Has X.face) {v} (g : X.Clear c v) :
    (r.hears h D).Gives (r.hears h B)
      (r.beam X i c v r.t) (D.beam B v r.n) :=
  (glint_step D X.has_table h B h.covers.basis r.n g).symm

lemma beam_sync {v} (g : X.Clear c v) : s.Sync (D.beam B v) := by
  intro m n l
  exact glint_sync D X.has_table B g l

end Buff

end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
