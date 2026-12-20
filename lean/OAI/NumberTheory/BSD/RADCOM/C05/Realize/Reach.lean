module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Spectator
import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Basic

/-!
# Pencil reach recurrence

For a matrix kernel K shifted along a spectator axis, start at
offset a. Move in steps h>0, via two walls. Construct a competitor
by repeatedly moving via the first wall and including also all
that is reachable from the start via the second wall (power).
Raw length after n steps:

* length at start +
* n times (length at start − length at offset a−h).

This uses left exactness through the middle and monicity of steps.
It yields the same formula for the price.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

open scoped Classical
namespace Spectator

variable {E : Experiment W G} {u : QCol ℕ} {b : ℝ}
  (S : Spectator E i u b)

/-- Multiplication by the indicated wall from a shifted location. -/
def action (c : Carrier C) (a : ℝ) (p : Wall ℤ) : Ev C.Arr :=
  fun t F A => (c.grid W t).d F p (S.offset a + A)

def reach (c : Carrier C) (z : Ev C.Cut) (a h : ℝ) : ℕ → Ev C.Cut
  | 0 => z.shift (S.offset a)
  | n+1 => fun t F A =>
    (S.action c (a+n*h) (S.drum h).p t F A).map (reach c z a h n t F A) ⊔
    (S.action c a (S.drum (n.succ*h)).q t F A).map ((z.shift (S.offset a)) t F A)

variable {c : Carrier C} {z : Ev C.Cut} {a d h : ℝ} {p : Wall ℤ} {l : Loc}

def slot (l : Loc) (a : ℝ) : Loc := l.jump (S.offset a)

lemma jump_slot (l : Loc) (e : S.offset a + p.wt = S.offset d) :
    (S.slot l a).jump p.wt = S.slot l d := by
  dsimp [slot, Loc.jump]
  rw [← add_assoc, add_comm p.wt, e]

lemma endpt (l : Loc) (e : S.offset a + p.wt = S.offset d) :
    (S.offset a + l.A) + p.wt = S.offset d + l.A := by
  rw [add_right_comm, e]

lemma step_p (e : a + h = d) :
    S.offset a + (S.drum h).p.wt = S.offset d := by
  rw [← e, S.offset_add, Drum.pw]; rfl

lemma step_q (e : a + h = d) :
    S.offset a + (S.drum h).q.wt = S.offset d := by
  rw [← e, S.offset_add, Drum.qw]; rfl

lemma slot_valid (k : l.Valid W S.next.axes) (a) :
    (S.slot l a).Valid W i.axes :=
  World.On.weaken (k.jump ((S.valid_offset a).mono k.axes.sub)) S.above.sub

section
variable [T.BasicLaws] [C.Linear KB] [C.Compatible KB] [C.Biexact]
    [hW : W.Good]
include hW

lemma mat (hc : c.Valid W i.axes) (hp : W.Step S.next.axes p)
    (e : S.offset a + p.wt = S.offset d) :
    Mat W S.next.axes (c.shift (S.offset a)) (c.shift (S.offset d)) (S.action c a p) := by
  rw [← e]; exact Mat.wall_shift (hc.mono S.above) hp (S.valid_offset a)

omit [T.BasicLaws] [C.Compatible KB] [C.Biexact] in
lemma flow (hp : W.Step S.next.axes p) (k : l.Valid W S.next.axes)
    (e : S.offset a + p.wt = S.offset d) :
    (S.slot l a).Flow W i.axes (fun c => l.read (S.action c a p)) (S.slot l d) := by
  rw [← S.jump_slot l e]
  exact (S.slot_valid k _).flow (hp.kmono k.axes.sub) rfl

omit [T.BasicLaws] [C.Compatible KB] [C.Biexact] in
lemma forward (hp : W.Step S.next.axes p) (k : l.Valid W S.next.axes)
    (t : Term W i.axes c z) (e : S.offset a + p.wt = S.offset d) :
    (l.read (S.action c a p)).map ((S.slot l a).read z) ≤ (S.slot l d).read z :=
  (S.flow hp k e).term t

lemma reach_term (t : Term W i.axes c z) (pos : 0 < h) (a) (n : ℕ) :
    Term W S.next.axes (c.shift (S.offset (a+n*h))) (S.reach c z a h n) := by
  have base := (t.mono S.above).shift (S.valid_offset a)
  induction n with
  | zero => simpa [reach]
  | succ n ih =>
    exact (ih.map (S.mat t.valid (S.valid_drum pos.le).p
      (S.step_p (by push_cast; ring)))).sup
      (base.map (S.mat t.valid (S.valid_drum (by positivity)).q (S.step_q rfl)))

omit [T.BasicLaws] [C.Compatible KB] [C.Biexact] in
lemma reach_le (t : Term W i.axes c z) (pos : 0 < h) (k : l.Valid W S.next.axes) (a) (n : ℕ) :
    l.read (S.reach c z a h n) ≤ (S.slot l (a+n*h)).read z := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact le_rfl
  | succ n ih =>
    exact sup_le ((Arr.map_mono _ ih).trans
      (S.forward (S.valid_drum pos.le).p k t (S.step_p (by push_cast; ring))))
      (S.forward (S.valid_drum (by positivity)).q k t (S.step_q rfl))

lemma reach_ok (t : Term W i.axes c z) (pos : 0 < h) (a) (n : ℕ) :
    (S.slide (Patch.term W c z) (a+n*h)).Sub S.next.axes (S.reach c z a h n) :=
  ⟨S.reach_term t pos a n, fun _ => bot_le,
    fun k => S.reach_le t pos (l := ⟨_,_,_⟩) k a n⟩

omit [T.BasicLaws] [C.Compatible KB] [C.Biexact] in
lemma q_reach (t : Term W i.axes c z) (h : ℝ) (k : l.Valid W S.next.axes) (a) (n : ℕ) :
    (l.read (S.action c a (S.drum (n*h)).q)).map ((S.slot l a).read z) ≤
      l.read (S.reach c z a h n) := by
  cases n
  · rw [Nat.cast_zero, zero_mul]
    exact S.forward (S.valid_drum le_rfl).q k t (S.step_q (add_zero a))
  · exact le_sup_right

lemma arrive (t : Term W i.axes c z) (pos : 0 < h) (k : l.Valid W S.next.axes) (a) (n : ℕ) :
    (l.read (S.action c (a-h) (S.drum (n.succ*h)).q)).map ((S.slot l (a-h)).read z) ≤
      l.read (S.reach c z a h n) := by
  let p := (S.drum h).q
  let r := (S.drum (n*h)).q
  have hp : W.Step S.next.axes p := (S.valid_drum pos.le).q
  have hr : W.Step S.next.axes r := (S.valid_drum (by positivity)).q
  have endp : S.offset (a-h) + p.wt = S.offset a := S.step_q (sub_add_cancel ..)
  have e : p + r = (S.drum (n.succ*h)).q := by
    rw [show (n.succ:ℝ)*h = h + n*h by push_cast; ring]
    rfl
  have j := S.slot_valid k (a-h)
  have w := ((t.valid.regular j.axes).wall j.face).add j.valid
    (hp.kmono k.axes.sub) (hr.kmono k.axes.sub) ⟨rfl,rfl⟩
  dsimp [slot,Loc.jump] at w
  rw [S.endpt l endp, e] at w
  change l.read (S.action c _ _) = l.read (S.action c a r) ⊚ l.read (S.action c (a-h) p) at w
  rw [w, Arr.map_comp]
  exact (Arr.map_mono _ (S.forward hp k t endp)).trans (S.q_reach t h k a n)

lemma monic (k : l.Valid W S.next.axes) (hc : c.Valid W i.axes) (a)
    (e : p.v = S.row) (pos : 0 < p.t) :
    (l.read (S.action c a p)).Mono := by
  have j := S.slot_valid k a
  have hp : W.Step {S.key} p := ⟨by rw [e]; exact Kinds.RayOn.unitRow (by simp),
    trivial,pos.le⟩
  have f := hp.singleton pos hp.ray.ray.1
  have m : S.key ∈ S.next.axes := Finset.mem_insert_self ..
  have dis : Disjoint ({S.key} : Finset ℕ) (l.t \ S.next.axes) := by simp [m]
  apply hc.mono_fresh j
  · change W.IsFace (l.t \ i.axes) (insert p l.face)
    rw [← Finset.singleton_union]
    exact (f.kunion k.face dis).kmono (Finset.union_subset
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨k.axes.sub m,S.step.fresh⟩))
      (Finset.sdiff_subset_sdiff le_rfl S.above.sub))
  · simpa [slot,Loc.jump] using f.kdisjoint k.face dis

omit [C.Tensor] [T.BasicLaws] [C.Linear KB] [C.Compatible KB] [C.Biexact] hW in
private lemma count {f g r t : C.Arr} (sq : IsPullback f g r t) (mf : f.Mono) (mt : t.Mono)
    {U V Z : C.Cut} (hz : g.comap V = Z) (inc : f.map Z ≤ U)
    (hu : U ≤ r.src.full) (hv : V ≤ t.src.full) :
    len (r.map U ⊔ t.map V) = len U + (len V - len Z) := by
  have hom := r.gap_map hu (t.map V)
  rw [gap_eq_sup, gap_eq, sq.base_change, hz, inf_of_le_right inc, mf.len_map, mt.len_map hv]
    at hom
  · linarith
  · rw [← hz]
    exact Arr.comap_le_full _ _ |>.trans (by wt)

lemma step_count (hz : Kernel W i.axes c z) (pos : 0 < h) (k : l.Valid W S.next.axes)
    (a) (n : ℕ) :
    len (l.read (S.reach c z a h (n+1))) =
      len (l.read (S.reach c z a h n)) +
        (len ((S.slot l a).read z) - len ((S.slot l (a-h)).read z)) := by
  let p := (S.drum h).p
  let q := (S.drum ((n+1:ℕ)*h)).q
  have hqpos : 0 < (n+1:ℕ)*h := by positivity
  have hp : W.Step S.next.axes p := (S.valid_drum pos.le).p
  have hq : W.Step S.next.axes q := (S.valid_drum hqpos.le).q
  have endp : S.offset (a-h) + p.wt = S.offset a :=
    S.step_p (sub_add_cancel ..)
  have endq : S.offset (a-h) + q.wt = S.offset (a+n*h) :=
    S.step_q (by push_cast; ring)
  let f := l.read (S.action c (a-h) q)
  let g := l.read (S.action c (a-h) p)
  let r := l.read (S.action c (a+n*h) p)
  let t := l.read (S.action c a q)
  have sq : IsPullback f g r t := by
    have j := S.slot_valid k (a-h)
    have w := (hz.valid.regular j.axes).lex j.face j.valid
      (hq.kmono k.axes.sub) (hp.kmono k.axes.sub) ⟨rfl,one_ne_zero⟩
    dsimp [slot, Loc.jump] at w
    rw [S.endpt l endp, S.endpt l endq] at w
    exact w
  have top : (S.slot l (a+n*h)).read (c.X W) = r.src :=
    ((S.flow hq k endq).on hz.valid).tgt.symm.trans sq.top
  have bot : (S.slot l a).read (c.X W) = t.src :=
    ((S.flow hp k endp).on hz.valid).tgt.symm.trans sq.bot
  refine count sq
    (S.monic k hz.valid _ rfl hqpos)
    (S.monic k hz.valid _ rfl hqpos) ?_ (S.arrive hz.term pos k a n) ?_ ?_
  · exact (S.flow hp k endp).kernel_comap (fun _ hc => S.monic k hc _ rfl pos) hz
  · rw [← top]
    exact (S.reach_le hz.term pos k a n).trans (hz.le (S.slot_valid k _))
  · rw [← bot]
    exact hz.le (S.slot_valid k _)

def image (c : Carrier C) (z : Ev C.Cut) (a h : ℝ) (n : ℕ) : Patch W :=
  Patch.term W (c.shift (S.offset (a+n*h))) (S.reach c z a h n)

lemma raw_step (hz : Kernel W i.axes c z) (pos : 0 < h)
    (w : W.Valid E.r A) (a) (n : ℕ) :
    let P := Patch.term W c z
    E.raw S.next (S.image c z a h (n+1)) A =
      E.raw S.next (S.image c z a h n) A +
        (E.raw S.next (S.slide P a) A - E.raw S.next (S.slide P (a-h)) A) := by
  simp only [image, Experiment.raw, slide, Patch.shift_term, Patch.wt_term, Shot.cut]
  rw [S.step_count hz pos (E.valid_start _ w)]
  rw [mul_add, mul_sub]
  rfl

end
variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW

lemma price_step (hz : Kernel W i.axes c z) (pos : 0 < h)
    (w : W.Valid E.r A) (a) (n : ℕ) :
    let P := Patch.term W c z
    E.price S.next (S.image c z a h (n+1)) A =
      E.price S.next (S.image c z a h n) A +
        (E.price S.next (S.slide P a) A - E.price S.next (S.slide P (a-h)) A) := by
  intro P
  have im (m) : (S.image c z a h m).Valid S.next.axes :=
    Patch.term_valid (S.reach_term hz.term pos a m)
  have sl (x) : (S.slide P x).Valid S.next.axes :=
    S.valid (Patch.term_valid hz.term) x
  refine tendsto_nhds_unique (E.eu_inf (im _) w)
    (((E.eu_inf (im n) w).add ((E.eu_inf (sl a) w).sub (E.eu_inf (sl (a-h)) w))).congr ?_)
  intro m
  rw [E.eu_eq (im (n+1)) w, E.eu_eq (im n) w, E.eu_eq (sl a) w, E.eu_eq (sl (a-h)) w,
    S.raw_step hz pos (E.valid_bump w m), S.raw_step hz pos (E.valid_bump w (2*m))]
  ring

/-- A competitor on the resulting translate with explicit price. -/
lemma achieve (hz : Kernel W i.axes c z) (pos : 0 < h)
    (w : W.Valid E.r A) (a) (n : ℕ) :
    let P := Patch.term W c z
    let Q := S.slide P (a+n*h)
    ∃ U, Q.Sub S.next.axes U ∧
      E.price S.next (Q.upto U) A =
        E.price S.next (S.slide P a) A +
        n * (E.price S.next (S.slide P a) A - E.price S.next (S.slide P (a-h)) A) := by
  dsimp only
  refine ⟨_, S.reach_ok hz.term pos a n, ?_⟩
  change E.price S.next (S.image c z a h n) A = _
  induction n with
  | zero => simp [image, reach, slide, Patch.shift_term]
  | succ n ih =>
    rw [S.price_step hz pos w, ih, Nat.cast_succ]
    ring

end Spectator
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
