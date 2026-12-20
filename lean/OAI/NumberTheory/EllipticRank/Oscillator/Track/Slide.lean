module
public import OAI.NumberTheory.RankCircuits.Leaf.Sled
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Brackets
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Replay

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

open Ice

/-- A sled session with spare rail at fixed shape. -/
@[internal] def plane (F : Rail) (H : Shape) : Keys E := front F ⋈ rear (uni H)

theorem plane_val (F : Rail) (H : Shape) (n) :
    plane (E:=E) F H n = hot (sleigh (F n) H n) := by
  rw [plane,jointKeys_val,front_val,rear_val,uni_val,boil_prod _ _ (by legal) (by legal)]
  standardize; rfl

theorem plane_ok {F : Rail} {H : Shape} (f : Briefly F) (h : Briefly H) :
    Cheap (plane (E:=E) F H) := (front_ok f).joint (rear_ok (by brief))

variable [Oven V] {c : Console E V} {F G U₁ U₂ : Rail} {H : Shape}

private theorem slide_one (f : Briefly F) (g : Briefly G) (h : Briefly H)
    (m : ∀ n, NSA.Mild glacierS (F n))
    (j : NSA.Mild glacierS H) (e : ∀ n, F n * H = G n) :
    (c.rise (plane F H)).Near snipS
      (c.twist (Ice.lift (E:=E) H⁻¹) (c.rise (plane G 1))) := by
  have t : Briefly (Ice.lift (E:=E) H⁻¹) := by brief
  have z := (plane_ok (E:=E) g (H:=1) (by brief)).fit
  rw [twist_rise c (by brief) z]
  unfold Console.rise Console.word
  refine near_bake tick_ok (by legal) (by legal) fun n k => ?_
  have l := (plane_ok (E:=E) f h).fit.ok n k
  have r := (replay_playable z t).ok n k
  have a : sleigh (E:=E) (F n) H n = sleigh ((G n)*H⁻¹) H⁻¹⁻¹ n := by rw [← e]; simp
  rw [plane_val,a] at l
  rw [replay_eval,plane_val] at r
  rw [plane_val,a,replay_eval,plane_val]
  have g' : NSA.Mild glacierS (G n) := e n ▸ (m n).mul j
  exact (sled_near c g' j.inv n l r).weaken (by trop)

/-- Echoing when sliding a frame forward (by doubled grid motion). -/
theorem slide (f : Briefly F) (g : Briefly G) (h : Briefly H)
    (m : ∀ n, NSA.Mild glacierS (F n)) (l : ∀ n, NSA.Mild glacierS (G n))
    (j : NSA.Mild glacierS H)
    (u : Briefly U₁) (v : Briefly U₂)
    (e : ∀ n, F n * H = U₁ n) (d : ∀ n, G n * H = U₂ n) :
    Echo snipS (c.rise (plane F H)) (c.rise (plane G H))
      (c.rise (plane U₁ 1)) (c.rise (plane U₂ 1)) :=
  (Echo.near (slide_one f u h m j e) (slide_one g v h l j d)
    (play_mod c (plane_ok f h).fit (plane_ok g h).fit)).trans (Echo.iso ..)

/-- Strip off the frozen spare rail at identity, using its horizontal invitation. -/
theorem Book.peel (b : Book c) (f : Briefly F) (g : Briefly G) :
    Echo snipS (c.rise (plane F 1)) (c.rise (plane G 1))
      (c.rise (front F)) (c.rise (front G)) := by
  let s : Ports := ★[w := opack aux](fun i => ∃ j, w j = i)
  have a : ∀ j, aux j ∈ s := by standardize; exact fun j => ⟨_,rfl⟩
  have o : ∀ j, lead j ∈ rest s := by standardize; simp
  have x := (front_ok (E:=E) f).fit; have y := (front_ok (E:=E) g).fit
  have z := (booked_rear (E:=E)).play
  exact (Echo.near (switch c x z) (switch c y z)
    (play_mod c (x.joint z) (y.joint z))).trans
    (b.right ((rear_zone a _).left booked_rear) ((front_zone o _).right x)
      ((front_zone o _).right y))
