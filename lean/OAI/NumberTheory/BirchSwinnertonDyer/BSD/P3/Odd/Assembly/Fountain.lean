module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Assembly.Brackets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Receives
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Exists


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Odd.Assembly
open P2 P4 P5 P5.Trial Log BSD.Bound
open Trip SharedCat

@[expose] public section

variable (R : Realization) [R.World] (T : Primary)

/-- A tuned source for a short extension. -/
structure Fountain (q : Pulse) (v ε : ℝ) where
  proper : Pulse.Proper T q
  pos : 0 < q.t
  long : q.p + q.t ≤ q.z
  width : q.p ≤ q.b.mass
  nonneg : 0 ≤ ε
  bound :
    (⌈R.b/q.d⌉₊ : ℝ) * ⌈q.t/R.b⌉₊ * Fintype.card T.obj.ι *
      ((q.L - q.S.mu) * q.d / R.b^2) ≤ ε
  post : Pulse.Envelope R T q
  spring : R.archL q.y T.obj.ι 0 q.d ⟶ R.archL q.y T.obj.ι 0 q.u
  short : spring ≫ R.cropL q.y T.obj.ι 0 q.u 0 q.d = 𝟙 _
  over : spring.over (q.pair R)
  lands (p : Nat.Primes) (n : ℕ) (h : (p,n) ∈ R.trialObs.tests v) :
    Subobject.push ((R.eye p n).map spring) ⊤ ≤ R.sheet q.y T q.bg q.h 0 q.u p n

structure Fountain.Flows {I : Type} {q : I → Pulse} {v ε : I → ℝ}
    (u : I → ℝ) (s : ∀ i, Fountain R T (q i) (v i) (ε i)) : Prop where
  moves : Pulse.Moves u q
  inv : ExpLin u (fun i => (q i).d⁻¹)
  g : R.plot.GoodOver (.quick u) (fun i => (s i).post.g)
  spring : Cheap R.plot (.quick u) (fun i => (s i).spring)

end

/-! ## Moving a landing -/

lemma raise {C : Coeff} {D : Type*} [Category* D] [Preadditive D] {W : Pole ⥤ D}
    {s t : ℝ} {f : Columns.RawPulse C W s t}
    {Z Z' : Pole} {p : Nat.Primes} {n : ℕ}
    (bw : Rect.Binary 0 W) (h : Z ≤ Z') (hz : ∀ u, (Columns.archBand s u).Fits Z')
    (l : f.Lands Z p n) :
    f.Lands Z' p n := by
  intro b
  obtain ⟨w,lift⟩ := l b
  refine ⟨fun i => w i ≫ W.go h, fun u U M hm a => ?_⟩
  simp only [Category.assoc, Pane.go_read_assoc bw (hz u)]
  exact lift u U M hm a

lemma fits_bg (b : Backdrop) (u : ℝ) :
    (Columns.archBand 0 u).Fits (b.atDepth 0) := by
  intro x _
  rw [Backdrop.atDepth, zero_smul, sub_zero]
  have h : b.pole x.lab = 0 := by
    rw [Backdrop.pole, PlaceOver.lab, Pole.uniform_inl, x.property]
    exact b.finite
  rw [h, Columns.archBand, Pane.band_hi]
  simp

/-! ## Drawing a column on y

Similar packing as `P5.Trial.Pour.pour` (which uses the same column
source *after* trials). Here the request can have general fee format.
-/

abbrev Mill (R : Realization) [R.World] (T : Primary) :=
  Columns.Mill T.obj R.plot R.sWire

variable {R : Realization} [R.World] {T : Primary} {M : Mill R T} {κ : ℝ}

structure Draw (M : Mill R T) (κ : ℝ) where
  j : Pulse.Job
  e : Pulse.Extra
  ok : Pulse.Extra.Valid T R.b (Fintype.card T.obj.ι) M.d κ j e

namespace Draw

open Raw

variable (r : Draw M κ)

abbrev q := Pulse.pack κ r.j r.e

def col : Columns.RawPulse T.obj (R.sWire (realAxis r.q.y)) 0 r.q.d :=
  M.pulse (Pulse.request r.j r.e) r.ok.mill

def spr : R.archL r.q.y T.obj.ι 0 r.q.d ⟶ R.archL r.q.y T.obj.ι 0 r.q.u :=
  sumDesc fun i => sumLift fun j => (r.col.entry j i r.q.u).raw

@[reassoc]
lemma entry (i j : T.obj.ι) :
    sumIncl _ i ≫ r.spr ≫ sumProj _ j = (r.col.entry j i r.q.u).raw := by
  rw [spr, sumIncl_desc_assoc, lift_sumProj]

lemma over : r.spr.over (r.q.pair R) :=
  sumDesc_over fun i => sumLift_over fun j k l =>
    (r.q.cross R).right ((r.col.entry j i r.q.u).raw_over k l)

lemma short : r.spr ≫ R.cropL r.q.y T.obj.ι 0 r.q.u 0 r.q.d = 𝟙 _ := by
  apply sumIncl_ext
  intro i
  apply sumProj_ext
  intro j
  rw [Category.assoc, Category.assoc, Category.comp_id]
  let g := Pane.crop Columns.arch (R.sWire (realAxis r.q.y)) 0 r.q.u 0 r.q.d
  change _ ≫ _ ≫ sumMap (fun _ => g.raw) ≫ _ = _
  rw [map_sumProj, entry_assoc]
  have sh : r.col.entry j i r.q.u ≫ g = r.col.entry j i r.q.d := by
    unfold g
    rw [Pane.crop_move _ (R.binary_sWire _) le_rfl]
    exact r.col.shorten j i r.ok.proper.read
  rw [r.col.exact] at sh
  refine (congrArg (RawOver.forget _).map sh).trans ?_
  split_ifs with e
  · subst j; rw [sumIncl_proj, CategoryTheory.Functor.map_id]
  · rw [sumIncl_proj_ne (Ne.symm e), Functor.map_zero]

lemma lands (p : Nat.Primes) (n : ℕ) (test : (p,n) ∈ R.trialObs.tests r.j.v) :
    Subobject.push ((R.eye p n).map r.spr) ⊤ ≤ R.sheet r.q.y T r.q.bg r.q.h 0 r.q.u p n := by
  have k : Pulse.Proper T r.q := r.ok.proper
  have hh := k.d_pos.trans_le k.reach
  refine R.receives _ _ _ hh ?_ (k.d_pos.le.trans k.read) _ _ r.col ?_ _ r.entry
  · rw [Backdrop.mass, k.bg]
    simpa [B] using hh.le
  · have hs := r.ok.sensor p n test.1 test.2
    exact raise (R.binary_sWire _) hs.2 (fits_bg r.q.bg)
      (M.lands _ r.ok.mill p n hs.1)

def fountain (hk : 0 < κ) (hk' : κ ≤ 1) (post : Pulse.Envelope R T r.q) :
    Fountain R T r.q r.j.v r.j.ε where
  proper := r.ok.proper
  pos := mul_pos hk r.j.pos
  long := (add_le_add le_rfl (mul_le_of_le_one_left r.j.pos.le hk')).trans r.j.long
  width := sub_nonneg.mp (r.j.pos.le.trans r.j.width)
  nonneg := r.j.ε_pos.le
  bound := r.ok.bound
  post := post
  spring := r.spr
  short := r.short
  over := r.over
  lands := r.lands

variable {I : Type} {u : I → ℝ}

lemma band (x : I → ℝ) {a : I → ℝ} (h : ExpLin u a) :
    R.plot.Good (.quick u) (fun i => (R.archL (x i) T.obj.ι 0 (a i)).proj) :=
  R.good_archL _ (Budget.room _ _)
    (Budget.quick_sm.mpr ((h.sub (.const u 0)).max (.const u 0)))

lemma cheap (r : I → Draw M κ) (mv : Pulse.Moves u (fun i => (r i).q))
    (hi : ExpLin u (fun i => (r i).q.d⁻¹)) :
    Cheap R.plot (.quick u) (fun i => (r i).spr) := by
  have hu : ExpLin u (fun i => (r i).q.u) := mv.u
  have hd : ExpLin u (fun i => (r i).q.d) := mv.d
  have hf : ExpLin u (fun i => M.F (((r i).q.d - 0) / (r i).q.d)) :=
    (ExpLin.const u (M.F 1)).congr fun i => by
      have hp : 0 < (r i).q.d := (r i).ok.proper.d_pos
      rw [sub_zero, div_self hp.ne']
  let y i := (r i).q.y
  refine Plot.Good.test (band y hu).row (band y hd).row fun {J} l a b => ?_
  have h := M.good ((Budget.quick u).comp l)
    (fun j => Pulse.request (r (l j)).j (r (l j)).e) (fun j => (r (l j)).ok.mill)
    (fun j => (a j).1) (fun j => (b j).1) (fun j => (r (l j)).q.u)
    ((Budget.quick_sm.mpr (hd.sub (.const u 0))).comp l)
    ((Budget.quick_sm.mpr hd).comp l) ((Budget.quick_sm.mpr hi).comp l)
    ((Budget.quick_sm.mpr (hu.sub (.const u 0))).comp l)
    ((Budget.quick_sm.mpr hf).comp l)
  exact Plot.Good.entry h (fun j => (a j).2) (fun j => (b j).2)

lemma moves_quick {qs : I → Pulse} (h : Pulse.Moves u qs) :
    Pulse.Moves (Budget.quick u).u qs := by
  cases h
  constructor <;> exact Controlled.mono (by assumption) (Budget.quick_speed u)

end Draw

public lemma fountains (R : Realization) [R.World] (T : Primary) (lo : T.Low) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
    ∀ {I : Type} {u : I → ℝ} {j : I → Pulse.Job}, Pulse.Job.Speed u j →
      ∃ (e : I → Pulse.Extra)
        (s : ∀ i, Fountain R T (Pulse.pack κ (j i) (e i)) (j i).v (j i).ε),
        Fountain.Flows R T u s := by
  obtain ⟨M⟩ := Columns.mill_low R T.obj lo
  obtain ⟨κ,hk,hk',tune⟩ := Pulse.tune T R.b (Fintype.card T.obj.ι) M.d
    R.b_pos (by positivity) M.one_le
  refine ⟨κ,hk,hk',?_⟩
  intro I u j speed
  obtain ⟨e,ok,mv,hi⟩ := tune speed
  obtain ⟨post,g⟩ := Pulse.post R T (Draw.moves_quick mv) (fun i => (ok i).proper)
  let r (i) : Draw M κ := ⟨j i, e i, ok i⟩
  exact ⟨e, fun i => (r i).fountain hk hk' (post i), mv, hi, g, Draw.cheap r mv hi⟩

end BSD.P3.Odd.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
