module
public import OAI.NumberTheory.EllipticRank.SAM.Mask
public import OAI.NumberTheory.EllipticRank.SAM.Return

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {A : NSA.Obj.{0}}
open Mask Flag IPred
namespace Screen
variable (s : Screen A V)

@[internal] def high (f : A ⟶ᵢ fixed ℝ) (t : ℝˢ) : IPred A := ★(fun a => t ≤ f a)
@[simp] theorem mem_high {f : A ⟶ᵢ fixed ℝ} {t : ℝˢ} {a : A} :
    a ∈ high f t ↔ t ≤ f a := by standardize; rfl

/-- Realize internal label weights as a flag. Upper cuts are the
corresponding masks. Adding agrees with pointwise adding (see `Paint.add`). -/
structure Paint (x : A → ℝˢ) (X : V.Flag) : Prop where
  grain : ∃ g : Grain G, ∀ a, x a ∈ g
  coeff : ∃ f : A ⟶ᵢ fixed ℝ, (fun a => f a) = x
  cut (t) : ∃ p, X.cut t = s.atSet p ∧ ∀ a, a ∈ p ↔ t ≤ x a

def canvas (f : A ⟶ᵢ fixed ℝ) (g : Grain G) (h : ∀ a, f a ∈ g) : V.Flag :=
  .make g (fun t => s.atSet (high f t)) {
    le w := s.mono fun a => by simp only [mem_high]; exact w _ (h a)
    full w := s.all fun a => mem_high.mpr (w _ (h a))
    empty w := s.none fun a h' => (w _ (h a)).not_ge (mem_high.mp h')
  }

@[legal] theorem legal_canvas : Legal s.canvas := by unfold canvas; legal

theorem paint_canvas (f g h) : s.Paint (fun a => f a) (s.canvas f g h) :=
  ⟨⟨g,h⟩,⟨f,rfl⟩,fun _ => ⟨_,rfl,fun _ => mem_high⟩⟩

theorem paint_const (b mb) : s.Paint (fun _ => b) (V.const b mb) := by
  refine ⟨⟨.single b mb,by simp⟩,?_, fun t => ?_⟩
  · refine ⟨iconst _ b, ?_⟩; funext; standardize; rfl
  · rw [cut_const]; split
    · exact ⟨_,s.full.symm,by simp [*]⟩
    · exact ⟨_,s.empty.symm,by simp [*]⟩

theorem paint_zero : s.Paint (fun _ => 0) 0 := s.paint_const _ _

open scoped Classical
theorem paint_flag (p : IPred A) :
    s.Paint (fun a => if a ∈ p then 1 else 0) (s.atSet p).flag := by
  refine ⟨⟨Grain.single 0 G.mod_zero ∪ Grain.single 1 G.mod_one,fun a => ?_⟩,?_,fun t => ?_⟩
  · split <;> simp
  · refine ⟨★(fun a => if p a then (1 : ℝ) else 0),?_⟩
    funext; split_ifs with h <;> standardize with h <;> simp [h]
  · rw [Sub.cut_flag]; split_ifs
    · refine ⟨_,s.empty.symm,fun a => ?_⟩; split <;> simp <;> grind
    · refine ⟨_,s.full.symm,fun a => ?_⟩; split <;> simp <;> grind
    · refine ⟨_,rfl,fun a => ?_⟩; split <;> grind

namespace Paint
variable {s} {X Y : V.Flag} {x y : A → ℝˢ}
variable (h : s.Paint x X)

theorem congr (h : s.Paint x X) (e : ∀ a, x a = y a) : s.Paint y X :=
  (funext e) ▸ h

include h

theorem mono (k : s.Paint y Y) (e : ∀ a, x a ≤ y a) : X ≤ Y := by
  intro t
  obtain ⟨p,ep,hp⟩ := h.cut t
  obtain ⟨q,eq,hq⟩ := k.cut t
  rw [ep,eq]
  exact s.mono fun a ha => (hq a).mpr (((hp a).mp ha).trans (e a))

theorem eq (k : s.Paint y Y) (e : ∀ a, x a = y a) : X = Y :=
  le_antisymm (h.mono k (fun a => (e a).le)) (k.mono h (fun a => (e a).ge))

theorem slice {t} {p} (e : ∀ a, a ∈ p ↔ t ≤ x a) : X.cut t = s.atSet p := by
  obtain ⟨q,hx,hq⟩ := h.cut t
  rwa [ipred_ext (fun a => (e a).trans (hq a).symm)]

theorem box {b} (e : ∀ a, |x a| ≤ b) (m : G.Mod b := by score_mod) : X.box b :=
  (within_iff _ _ _ m.neg m).mpr ⟨(s.paint_const _ _).mono h (fun a => (abs_le.mp (e a)).1),
    h.mono (s.paint_const _ _) (fun a => (abs_le.mp (e a)).2)⟩

omit h in
theorem high_cut {f : A ⟶ᵢ fixed ℝ} (k : s.Paint (fun a => f a) X) (t) :
    X.cut t = s.atSet (high f t) := k.slice fun _ => mem_high

theorem add (k : s.Paint y Y) : s.Paint (fun a => x a + y a) (X+Y) := by
  obtain ⟨f,rfl⟩ := h.coeff
  obtain ⟨g,rfl⟩ := k.coeff
  obtain ⟨r,hr⟩ := h.grain
  obtain ⟨u,hu⟩ := k.grain
  let sum : A ⟶ᵢ fixed ℝ := ★(fun a => f a + g a)
  have e (a) : sum a = f a + g a := by standardize; rfl
  refine ⟨⟨r+u,fun a => Grain.add_mem (hr a) (hu a)⟩,⟨sum,funext e⟩,fun t => ?_⟩
  refine ⟨high sum t, le_antisymm ?_ ?_, by simp [e]⟩
  · rw [cut_add_le]
    intro a b l
    rw [h.high_cut,k.high_cut,←s.cap (fun _ => mem_cap)]
    apply s.mono
    simp only [mem_cap,mem_high,e]
    rintro _ ⟨l1,l2⟩
    exact l.trans (add_le_add l1 l2)
  · obtain ⟨p,hp⟩ := (show Legal (fun i => high f (r.weight i) ∩ₚ high g (t-r.weight i))
        by legal).internal
    apply s.cover p
    · intro a ha
      obtain ⟨i,hi⟩ := Grain.exists_weight_eq (hr a)
      rw [mem_high,e] at ha
      exact ⟨i,by rw [←congrFun hp i,hi]; simp; linarith only [ha]⟩
    · intro i
      rw [←congrFun hp i,s.cap (fun _ => mem_cap),←h.high_cut,←k.high_cut]
      exact le_cut_add (by linarith only)

theorem shift (b mb) : s.Paint (fun a => x a + b) (X.shift b mb) :=
  plus_const X ▸ h.add (s.paint_const b mb)

theorem scale {b} (p : 0 ≤ b) (m : G.Mod b := by score_mod) :
    s.Paint (fun a => b * x a) (X.scale b m) := by
  rcases p.eq_or_lt with e|p
  · subst b
    simpa [scale_of_nonpos] using s.paint_zero
  obtain ⟨f,rfl⟩ := h.coeff
  obtain ⟨r,hr⟩ := h.grain
  refine ⟨⟨r.map (fun z => b*z) (fun _ h => m.mul (r.mod h)),
    fun a => Grain.mem_map.mpr ⟨_,hr a,rfl⟩⟩,⟨★(fun a => b * f a),?_⟩,fun t => ?_⟩
  · funext; standardize; rfl
  · rw [cut_scale p,h.high_cut]
    exact ⟨_,rfl,by simp [div_le_iff₀' p]⟩

theorem axis (k : s.Paint y Y) (e : ∀ a, x a + y a = 0) : Axis X Y :=
  (h.add k).eq s.paint_zero e

theorem improves (k : s.Paint y Y) (e : ∀ a, x a + y a = 0)
    {z Z} (l : s.Paint z Z) (F : V.Flag) :
    F.pair Z ≤ (ringBack X Y F).pair Z :=
  (h.axis k e).improves _ _ (((l.add k).add h).eq l (fun a => by linarith only [e a]))

end Paint
end Screen
end OAI.NumberTheory.EllipticRank.SAM
