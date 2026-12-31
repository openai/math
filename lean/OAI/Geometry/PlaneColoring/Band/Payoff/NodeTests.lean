module

public import OAI.Geometry.PlaneColoring.Band.Payoff.Geometry

/-!
# Payoff: node tests
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Payoff
open Pipes Book SIMD
open Cover

variable {H : Cover} {s : Score H} {d : Tree}

lemma has_view [Census s] {x : ℂ} (hx : H.Crown x) : ∃ v : View s, v.x = x := by
  apply Census.has_view
  rcases hx with ⟨hx,_⟩ | hx <;> unfold Node <;> omega

def choice (p : PreferredFrames d s) (t : Biases) (v : View s) : Palette :=
  (p.view v).pal (bias t (p.ctx v)).wide

def tagging (p : PreferredFrames d s) (t : Biases) (x : ℂ) : Palette :=
  Classical.epsilon fun r => ∃ v, v.x = x ∧ r = choice p t v

lemma tagging_eq (p : PreferredFrames d s) (t : Biases) (v : View s) :
    tagging p t v.x = choice p t v := by
  obtain ⟨w,e,h⟩ : ∃ w, w.x = v.x ∧ tagging p t v.x = choice p t w :=
    Classical.epsilon_spec (p := fun r => ∃ w, w.x = v.x ∧ r = choice p t w)
      ⟨_,v,rfl,rfl⟩
  rw [h,choice,p.view_eq e,p.ctx_eq e]
  rfl

variable [d.Good] {p : PreferredFrames d s} {t : Biases}

lemma sym {i : Ctx} {v : View s} (f : p.fits v i) (a : Ang) :
    p.node.Sym i (v.pipe a) :=
  PreferredFrames.node_sym.mpr ⟨v,a,f,rfl⟩

lemma pair {i : Ctx} {v : View s} (f : p.fits v i) (a b : Ang) :
    p.node.Pair i (v.pipe a) (v.gap a b) (v.pipe b) :=
  PreferredFrames.node_pair.mpr ⟨v,a,b,f,rfl,rfl,rfl⟩

lemma nodeGoal (hn : ¬FailNode p t) {i : Ctx} {v : View s}
    (f : p.fits v i) (l : d.leaf i) (x : Bool) :
    NodeGoal d t i x :=
  by_contra fun h => hn ⟨i,x,f.valid,l,h,PreferredFrames.node_has.mpr ⟨_,f⟩⟩

variable [Sound]

lemma noP (hn : ¬FailNode p t) (v : View s) : v.ty ≠ 1 := by
  rw [← p.ty v]
  exact (nodeGoal hn (p.fits_ctx v) (p.leaf v) false).1

lemma ty_zero (hn : ¬FailNode p t) (v : View s)
    (hx : H.Crown v.x) : v.ty = 0 := by
  have test : ∀ q : Ty, q.crown → q ≠ 1 → q = 0 := by decide
  exact test _ (v.crown.mpr hx) (noP hn v)

variable [Census s]

lemma card_four (hn : ¬FailNode p t) (x : ℂ) : (H.M x).card ≤ 4 := by
  by_cases hx : H.Node x
  · obtain ⟨v,rfl⟩ := Census.has_view (s := s) hx
    have test : ∀ q : Ty, q ≠ 1 → (maskCount q.pal).toNat ≤ 4 := by decide
    rw [v.card]
    exact test _ (noP hn v)
  · unfold Node at hx; omega

variable [H.Good] [H.HasParity]

lemma localTest
    (hn : ¬FailNode p t)
    (hp : ¬FailPipe p t)
    (hs : ¬FailSpacing p t)
    {i : Ctx} {v : View s} (f : p.fits v i) (l : d.leaf i)
    (h : H.Crown v.x) : Tag.Local s v.x (v.pal (bias t i).wide) := by
  let w := bias t i
  have hv := ty_zero hn v h
  have hty := f.ty.trans hv
  have live := ((nodeGoal hn f l false).2 hty).1
  have ty (a : Ang) : (v.pipe a).ty = 0 := (v.pipe_ty a).trans hv
  have next (a : Ang) (ha : s.active v.x a) (hc : H.Crown (v.x+dir a)) : toD (v.pipe a) :=
    let on := (v.pipe_on a).mpr ha
    ⟨on,ty_zero hn (v.next a on) hc⟩
  have test (a : Ang) (x : Bool) : PipeGoal d w (v.pipe a) x :=
    by_contra fun h => hp ⟨_,_,_,_,live,ty _,h,sym f a⟩
  constructor
  · exact vblocker hv _
  · intro a ha r
    have on := (v.pipe_on a).mpr ha
    apply vcrown (v := v.next a on)
    rw [← vnarrow hv, ← v.pal_pipe a on] at r
    exact (test a false).1 on (v.pal_subset.mp r)
  · intro a b ha ta ca hb cb dist
    exact hs ⟨_,_,_,_,_,live,ty _,ty _,
      ⟨next a ha ca,(vtip hv w).mpr ta⟩,next b hb cb,
      gap_unit v dist,sym f a,sym f b,pair f a b⟩
  · intro j hj
    obtain ⟨x,hx⟩ := vouter hv hj
    obtain ⟨a,_,hit,_⟩ := f.mark (((nodeGoal hn f l x).2 hty).2)
    exact ⟨a,_,rfl,vhit hv hx ((test a x).2 hit)⟩

lemma localTag
    (hn : ¬FailNode p t)
    (hp : ¬FailPipe p t)
    (hs : ¬FailSpacing p t)
    (x : ℂ) (h : H.Crown x) : Tag.Local s x (tagging p t x) := by
  obtain ⟨v,rfl⟩ := has_view (s := s) h
  rw [tagging_eq, choice]
  simpa only [p.view_x] using localTest hn hp hs (p.fits_ctx v) (p.leaf v)
    (by simpa only [p.view_x])

end OAI.Geometry.PlaneColoring.Band.Payoff
