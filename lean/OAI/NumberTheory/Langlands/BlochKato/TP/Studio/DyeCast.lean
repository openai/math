module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Dye
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Cast
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score.FrameStep

/-!
# Dye from a source casts a Fabric
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Lens DC Filter Bar
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

section
variable {D : Type} [AddCommGroup D] [PartialOrder D]
  {F : Fabric R D} {s : Score D} {p : D → Submodule R M} {f : T R M ⟶d F.A}

private lemma acyclic (h : F.Reveals s p f) (d)
    (clear : ∀ n, s.Clear (fun u => p (d+u)) n) :
    (F.w d).cx.AtMost 0 := by
  intro i hi
  have H (n) : (s.crate (h.ramp d) n).cx.Van i := by
    induction n with
    | zero =>
      apply DC.van_of
      intro x
      ext j
      cases j
      simp [p_stage,Dot.wt,hi.ne]
    | succ n ih => exact ((s.clear_quasi _ _ (clear n)).van_iff i).mp ih
  rw [van_iff]
  intro x hp hx
  obtain ⟨n,z,hz⟩ := (h.late x.2).exists
  let g := (f.comp (flash R M n)).restrict (s.crate (h.ramp d) n) (F.w d)
    (fun y hy => (h.burst_w d n _).mpr hy)
  have ig : Function.Injective g.f := by
    intro u v he
    exact Subtype.ext (burst_inj R M n (h.inj (congrArg Subtype.val he)))
  let y : (s.crate (h.ramp d) n).cx :=
    ⟨z,(h.burst_w d n z).mp (by rw [hz]; exact x.2)⟩
  have e : g.f y = x := Subtype.ext hz
  obtain ⟨u, hu⟩ := (DC.van_iff _ _).mp (H n) y
    (ig (by rw [← g.p_f,e,hp])) (ig (by rw [← g.d_f,e,hx,map_zero]))
  exact ⟨g.f u, by rw [g.d_f,hu,e]⟩

private lemma bw_sup (h : F.Reveals s p f) {d e g : D} {n} {y}
    (hx : f.f (burst R M n y) ∈ (F.w d).space)
    (hs : ∀ i : Dot n, p (d+s.bill i) ≤ p (e+s.bill i) ⊔ p (g+s.bill i)) :
    f.f (burst R M n y) ∈ (F.w e).space ⊔ (F.w g).space := by
  rw [h.burst_w] at hx
  have H (i : Dot n) := Submodule.mem_sup.mp (hs i (hx i))
  choose a ha b hb eq using H
  rw [show y = a+b from (funext eq).symm, map_add,map_add]
  exact Submodule.add_mem_sup ((h.burst_w ..).mpr ha) ((h.burst_w ..).mpr hb)

end

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
local notation "D" => Twist P S

variable {t : Bar P S B} {X : Twist P S → Submodule R M}
  {F : Fabric R (Twist P S)} {s : Score (Twist P S)} {f : T R M ⟶d F.A}

lemma Bar.Dye.van (h : t.Dye X F s f) (hx : t.Seed X) (d)
    (crt : ∀ e : D, d ≤ e → e.2 = d.2 → ∀ i a b, a ⊓ b = 0 →
      Cover (t.sat X) (mark i a) (mark i b) e) :
    (F.w d).cx.AtMost 0 := by
  refine acyclic (h.reveals hx) d (fun n j => ?_)
  obtain ⟨i,a,b,hab,l,r⟩ := h.loud.labels n
  simp only [Score.bill,l,r,←add_assoc]
  obtain ⟨hp,he⟩ := h.loud.cost (s.can_bill j)
  exact ⟨hx.sat_mark_meet i (hab ▸ inf_le_left) (hab ▸ inf_le_right) hab _,
    crt _ (le_add_of_nonneg_right hp) (by simp [he]) i a b hab⟩

/-- The lift criterion through late shifts. -/
lemma Bar.Dye.sup (h : t.Dye X F s f) (hx : t.Seed X) (d e g)
    (hs : ∀ᶠ u in s.late, t.sat X (d+u) ≤ t.sat X (e+u) ⊔ t.sat X (g+u)) :
    (F.w d).space ≤ (F.w e).space ⊔ (F.w g).space := by
  intro x hxd
  obtain ⟨k,hk⟩ := hs
  obtain ⟨n,⟨y,rfl⟩,hn⟩ := ((h.late hxd).and (eventually_ge_atTop k)).exists
  exact bw_sup (h.reveals hx) hxd (hk n hn)

lemma Bar.Dye.lift (h : t.Dye X F s f) (hx : t.Seed X) :
    t.Lift X (fun d => (F.w d).space) where
  rise := F.mono
  meet a b hm d x hx' := by
    obtain ⟨n,y,rfl⟩ := (h.late hx'.1).exists
    have hb := (h.reveals hx).burst_w
    have hl := (hb _ n y).mp hx'.1
    have hr := (hb _ n y).mp hx'.2
    refine (hb _ _ _).mpr fun i => hm _ ⟨?_,?_⟩
    · rw [add_right_comm]; exact hl i
    · rw [add_right_comm]; exact hr i
  test d x hxd v _ := by
    classical
    obtain ⟨k,hk⟩ := h.loud.late_shift hx.ok.bed v
    obtain ⟨n,⟨y,rfl⟩,hn⟩ := ((h.late hxd).and (eventually_ge_atTop k)).exists
    let p (i : Dot n) := (s.bill i).1
    have eq (i : Dot n) : s.bill i = rect (p i) :=
      Prod.ext rfl (h.loud.cost (s.can_bill i)).2
    refine ⟨Finset.univ.image p, ?_, fun e g hs => bw_sup (h.reveals hx) hxd fun i => ?_⟩
    · simp only [Finset.mem_image]
      rintro _ ⟨i,-,rfl⟩ j
      rw [← Bed.shift_rect_apply, ← eq]
      exact hk n hn i j
    · rw [eq]; exact hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma Bar.Dye.cast (h : t.Dye X F s f) (hx : t.Source X) :
    t.Cast X F (f.f.comp (eta R M)) where
  toLift := h.lift hx.toSeed
  pos := h.pos
  inj := h.inj.comp (eta_inj R M)
  maps d := ((h.reveals hx.toSeed).W d).ge
  w_high d hd := by rw [(h.reveals hx.toSeed).W, hx.sat_eq hd]
  van d hd := by
    refine h.van hx.toSeed d ?_
    intro e he eq i a b hab
    have hi : t.High e := hd.up hx.ok he (fun r => by rw [eq]; exact hd.1 r)
    have ha : 0 ≤ a := hab ▸ inf_le_left
    have hb : 0 ≤ b := hab ▸ inf_le_right
    have h1 := hi.mark (i := i) hx.ok ha
    rw [Cover,hx.sat_eq h1,hx.sat_eq (hi.mark hx.ok hb),hx.sat_eq (h1.mark hx.ok hb)]
    exact hx.crt i ha hb hab _ hi

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
