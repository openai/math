module
public import OAI.NumberTheory.EllipticRank.Low.Slides

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

theorem zoomSmall {s : Obs r.L} (t : Tune r.G r.L)
    {I : NSA.Obj} [s.q.Small I] : (t.zoom s).q.Small I :=
  inferInstanceAs (s.q.Small I)

attribute [local instance] zoomSmall

open Slide

variable [Sized h t]

def Playbill.theater (p : Playbill h t) : HX r.L r.sig where
  Pin := h.seat t
  Zone := Slide p
  repr s u := u.repr s
  length u := u.length

  act f := (h.shift f).apply
  act_add := by intros; simp
  act_id := by intros; simp
  act_comp := by intros; simp
  act_add_map := by intros; dsimp only; rw [Hall.shift_add]; simp

  ext := Slide.by_top
  length_mono u v := by
    rw [u.play.incl v.play,u.play.size,v.play.size]
    exact Film.len_mono
  detect s u v := by
    rw [u.play.incl v.play,v.play.incl u.play,u.play.size,v.play.size]
    exact fun k => Film.detect k s

  botZone := Slide.bot p
  imageZone := Slide.image
  cutZone := Slide.ker
  prodZone := Slide.prod

  repr_bot a s := by ext; simp [plays_bot.watch]
  repr_image u f _ y := by
    simp [(plays_image u.play f).watch,Hom.mem_image,u.play.watch]
  repr_cut u f _ x := by
    simp [(plays_ker u.play f).watch,u.play.watch]
  repr_prod u v _ z := by
    simp [(plays_prod u.play v.play).watch,u.play.watch,v.play.watch]
  rank_length u f := by
    rw [(plays_ker u.play f).size,(plays_image u.play f).size,u.play.size]
    exact Film.rank _ _

  pinSpace s := (h.B.pinSpace (t.zoom s)).witness
  zoneSpace := h.filmSpace.witness
  legal_zero s := by legal
  legal_add s := by legal
  legal_act s := by legal
  legal_length := Slide.legal_length
  legal_botZone := Slide.legal_bot
  legal_imageZone := Slide.legal_image
  legal_cutZone := Slide.legal_ker
  legal_prodZone := Slide.legal_prod
  lift_image {s I A B u f y} hA hB hu hf hy k := by
    obtain ⟨U,hU,e⟩ := Plays.legal.mp hu
    obtain ⟨x,hx,d⟩ := Hom.lift_image (fun i => h.shift (f i)) (fun i => (U i).montage)
      y (fun i => by simpa [(plays_image (e i) _).watch] using k i)
    exact ⟨x,hx,fun i => ⟨((e i).watch _).mpr (d i).1,(d i).2⟩⟩

  tuple := h.tuple
  piZone := Slide.pi
  legal_tuple s := by
    legal_intro P I hI sm _sm
    have (p : P) := s.small (I p)
    legal
  legal_piZone := Slide.legal_pi
  tuple_eval {s I} _ _ hA _ hx i := by
    have := s.small I
    exact h.tuple_get hA hx i
  tuple_ext {s I} _ _ hA := by
    have := s.small I
    exact h.joint hA
  repr_pi hA u hu x := by
    obtain ⟨U,hU,e⟩ := Plays.legal.mp hu
    rw [(plays_pi hA hU e).watch,h.mem_pi hA hU]
    exact forall_congr' fun i => ((e i).watch _).symm

  rplot u := ∃ U, p.Stock U ∧ ∀ i, Plays (U i) (u i)
