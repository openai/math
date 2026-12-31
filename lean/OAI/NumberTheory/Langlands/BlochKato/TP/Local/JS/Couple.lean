module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Linear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Race

/-!
# Two lights and complementary speed bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio Real LinearMap DuoLight

variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric E.R D} {ex ey : ℝ →+o D} {p : ℕ} [Fact p.Prime]

structure Couple (x : Lit p F ex) (y : Lit p F ey) : Prop where
  speedX : x.Speed
  speedY : y.Speed
  comm : x.Comm y
  modp (K d) : (p : Module.End E.R ((F.slot K d).cycles 0)) = 0

variable {x : Lit p F ex} {y : Lit p F ey} {K : Set D} {d : D}

namespace Couple

variable (c : Couple x y)

def duet (sx : F.Seen ex K d) (sy : F.Seen ey K d) :
    DuoLight p →+* Module.End E.R ((F.slot K d).cycles 0) :=
  Duet.eval (c.modp K d) (sing x sx) (sing y sy) (sing_comm c.comm sx sy)

variable (sx : F.Seen ex K d) (sy : F.Seen ey K d)

lemma duetX (a : Light p) : c.duet sx sy (beamX a) = sing x sx a := Duet.eval_x ..

lemma duetY (a : Light p) : c.duet sx sy (beamY a) = sing y sy a := Duet.eval_y ..

lemma natural {d' K'} (sx' : F.Seen ex K' d') (sy' : F.Seen ey K' d') (le : d ≤ d')
    (i : F.To K d K' d') (z : DuoLight p) :
    c.duet sx' sy' z ∘ₗ i.map.cycles 0 = i.map.cycles 0 ∘ₗ c.duet sx sy z := by
  induction z using Duet.induction with
  | hx a => rw [← show beamX a = Duet.x a from rfl, duetX, duetX]; exact sing_natural _ _ _ le _ _
  | hy a => rw [← show beamY a = Duet.y a from rfl, duetY, duetY]; exact sing_natural _ _ _ le _ _
  | add _ _ ha hb => rw [map_add,map_add,add_comp,comp_add,ha,hb]
  | mul _ _ ha hb =>
    rw [map_mul,map_mul,Module.End.mul_eq_comp,Module.End.mul_eq_comp,comp_assoc,hb,
      ← comp_assoc,ha,comp_assoc]

variable (oy : Overhang F ex ey K)

def act (d : D) {t : ℝ} (ht : 0 ≤ t) : DuoLight p →+* Module.End E.R (SectionOf F ex K d t) :=
  c.duet (F.seen_insert _ ht) (oy d ht)

lemma refrain (z : DuoLight p) : Refrain x (fun d _ ht => c.act oy d ht z) where
  comm d _ ht a := by
    unfold act volume
    rw [← c.duetX _ (oy d ht)]
    exact (Commute.all _ _).map _
  natural le _ _ _ _ i := c.natural _ _ _ _ le i z

variable (tx : Track F ex K d)
def play : Play (tx.tape c.speedX) (DuoLight p) :=
  fun _ _ h => c.act oy _ (sub_nonneg.mpr h)

lemma law : Play.Law _ (c.play oy tx) where
  comm h a := ((c.refrain oy a).signal tx c.speedX).comm h
  inc h k a := ((c.refrain oy a).signal tx c.speedX).past_inc h k
  cut h k a := ((c.refrain oy a).signal tx c.speedX).past_cut h k

end Couple

structure Link (F : Fabric E.R D) (ex ey : ℝ →+o D) (K : Set D) (l h fx fy : ℝ) : Prop where
  fx0 : 0 ≤ fx
  fy0 : 0 ≤ fy
  guardY {s} (hs : 0 ≤ s) : F.Guard (insert (ex s) K) (ey (fy + exp h * s))
  guardX {t} (ht : 0 ≤ t) : F.Guard (insert (ey t) K) (ex (fx + exp (-l) * t))

variable {l h fx fy : ℝ}

omit [IsOrderedAddMonoid D] in
lemma seen_guard {v : ℝ} (hv : 0 ≤ v) (k : F.Guard K (ey v)) :
    F.Seen ey K d :=
  ⟨v,hv,by simpa using k.le (d - ey v)⟩

lemma guard_to {u : D} {v t : ℝ} (hv : 0 ≤ v) (k : F.Guard (insert u K) (ey v)) (vt : v ≤ t) :
    F.To (insert (ey t) K) d (insert u K) d := by
  refine (F.shortenTo ey K d hv vt).trans ⟨le_rfl, ?_⟩
  rw [F.den_insert k.nonneg]
  exact sup_le (by simpa using k.le (d - ey v)) (F.den_subset (Set.subset_insert ..) _)

namespace Link

variable (g : Link F ex ey K l h fx fy) {s s' t : ℝ}
include g

omit [IsOrderedAddMonoid D] in
lemma over : Overhang F ex ey K :=
  fun _ _ hs => seen_guard (add_nonneg g.fy0 (by positivity)) (g.guardY hs)

lemma toX (d : D) (hs : 0 ≤ s) (hys : fy + exp h * s ≤ t) :
    F.To (insert (ey t) K) d (insert (ex s) K) d :=
  guard_to (add_nonneg g.fy0 (by positivity)) (g.guardY hs) hys

lemma toY (d : D) (ht : 0 ≤ t) (hxs : fx + exp (-l) * t ≤ s) :
    F.To (insert (ex s) K) d (insert (ey t) K) d :=
  guard_to (add_nonneg g.fx0 (by positivity)) (g.guardX ht) hxs

lemma onto (pl : Plenty F ex K d) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (i : F.To (insert (ey t) K) d (insert (ex s) K) d) :
    Function.Surjective (i.map.cycles 0) := by
  intro z
  obtain ⟨w,rfl⟩ := pl hs (le_max_left s (fx + exp (-l)*t)) z
  exact ⟨(g.toY d ht (le_max_right s _)).map.cycles 0 w,
    Subtype.ext ((g.toY d ht (le_max_right s _)).map_trans i w.val)⟩

lemma slow (c : Couple x y) (pl : Plenty F ex K d)
    (hs : 0 ≤ s) (V : Sector p) {b : TiltO p} (nz : b ≠ 0)
    (low : ∀ r ∈ V, fy + exp h * s ≤ r.h * tv b) :
    c.act g.over d hs (Y b * beamY V.ind) = 0 := by
  have i := g.toX d hs le_rfl
  have ht : 0 ≤ fy + exp h*s := add_nonneg g.fy0 (by positivity)
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := g.onto pl hs ht i z
  have van := stops c.speedY K d ht V nz low
  unfold volume at van
  unfold Couple.act
  rw [mul_comm,Y_eq,← map_mul,Couple.duetY,← LinearMap.comp_apply,
    sing_natural _ (F.seen_insert _ ht) _ le_rfl,van]
  simp

lemma fast (c : Couple x y) (plx : Plenty F ex K d) (ply : Plenty F ey K d)
    (reg : F.RadReg ey K)
    (hs' : 0 ≤ s') (k : s' ≤ s)
    (V : Sector p) {b : TiltO p} (nz : b ≠ 0) (ht : 0 ≤ t)
    (xt : fx + exp (-l) * t ≤ s') (bound : ∀ r ∈ V, r.h * tv b ≤ t)
    {z} (hz : (F.shortenTo ex K d hs' k).map.cycles 0 z = 0) :
    c.act g.over d (hs'.trans k) (beamY V.ind) z ∈ range (c.act g.over d (hs'.trans k) (Y b)) := by
  have i := g.toX d (hs'.trans k) (le_max_left _ t)
  have j := g.toY d ht xt
  have r := le_max_right (fy + exp h*s) t
  obtain ⟨w,rfl⟩ := g.onto plx (hs'.trans k) (ht.trans r) i z
  have short := F.shortenTo ex K d hs' k
  have zero : (F.shortenTo ey K d ht r).map.cycles 0 w = 0 := by
    have h := congrArg Subtype.val (congrArg (j.map.cycles 0) hz)
    simp only [map_zero,DC.Hom.cycles_val] at h
    rw [i.map_trans short,(i.trans short).map_trans j] at h
    exact Subtype.ext h
  obtain ⟨v,hv⟩ := passes c.speedY reg ply ht r V nz bound zero
  unfold Couple.act
  rw [Y_eq,Couple.duetY,Couple.duetY]
  refine ⟨i.map.cycles 0 v, ?_⟩
  have nat := sing_natural y (F.seen_insert (K := K) ey (ht.trans r)) (g.over _ (hs'.trans k)) le_rfl i
  unfold volume at hv
  rw [← LinearMap.comp_apply,nat,LinearMap.comp_apply,hv,
    ← LinearMap.comp_apply, ← nat,LinearMap.comp_apply]

end Link

lemma Couple.race (c : Couple x y) (g : Link F ex ey K l h fx fy)
    (tx : Track F ex K d) (ty : Track F ey K d)
    (stone : ∀ d ⦃t⦄, 0 ≤ t → E.Stone (SectionOf F ex K d t)) :
    Race (c.play g.over tx) l h fx fy where
  toLaw := c.law g.over tx
  stone u := stone _ (sub_nonneg.mpr u)
  stop_x s U _ nz slow := by
    unfold play act
    erw [mul_comm,X_eq,← map_mul,Couple.duetX]
    exact stops c.speedX K _ (sub_nonneg.mpr s) U nz fun r hr => by linarith only [slow r hr]
  stop_y s V _ nz slow := g.slow c (tx.plenty 0) (sub_nonneg.mpr s) V nz (fun r hr => by
    rw [sub_zero]; linarith only [slow r hr])
  pass_x s k U _ nz fast z hz := by
    unfold play act
    erw [X_eq,Couple.duetX,Couple.duetX]
    exact passes c.speedX tx.reg (tx.plenty 0) (sub_nonneg.mpr s) (sub_le_sub_right k 0)
      U nz (fun r hr => by linarith only [fast r hr]) hz
  pass_y s k V _ nz _ ht bound fast z hz := by
    have ply : Plenty F ey K (d-ex 0) := by simpa using ty.plenty_here
    exact g.fast c (tx.plenty 0) ply ty.reg (sub_nonneg.mpr s) (sub_le_sub_right k 0)
      V nz (zero_le_one.trans ht) (by simpa using bound) (fun r hr => by linarith only [fast r hr]) hz

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
