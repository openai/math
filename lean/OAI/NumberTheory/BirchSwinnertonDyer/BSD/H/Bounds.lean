module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BoxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Zoom.Zoom

/-!
# Full and branch germ depths, bounds in context, and composition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField MeasureTheory Filter Twist

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {ι L M D E : Type}

variable {A B : BandAlg (CPlus p)} {a : BoxShape p K} {P : Page}
  {q : Plane} {h j h' j' : ℝ} {w w' : Twist (Font p A) K}
  {l : Listener D A} {l' : Listener D B} {z : D → 𝓞 K}
  {u v : Base} {x y : Stain}

namespace BandAlg.GFull

omit [NumberField K]

lemma mono (g : A.GFull P q h w) (le : h' ≤ h) : A.GFull P q h' w :=
  fun _ b i k => (g b i k).mono le_rfl le

lemma nonpos (hh : h ≤ 0) : A.GFull P q h w :=
  fun _ _ _ _ => .nonpos hh

lemma vanished {U : Cell} (m : q ∈ U) (zero : A.twistProj P U w = 0) :
    A.GFull P q h w := by
  intro _ b i k
  refine .of m ?_
  rw [← coeff_twistProj, zero, map_zero]
  exact .zero

lemma add (g : A.GFull P q h w) (g' : A.GFull P q h w') :
    A.GFull P q h (w+w') := by
  intro _ b i k
  rw [map_add]; exact (g b i k).add (g' b i k)

lemma neg (g : A.GFull P q h w) : A.GFull P q h (-w) := by
  intro _ b i k
  rw [map_neg]; exact (g b i k).neg

end BandAlg.GFull

namespace BoxShape.Clear

lemma nonpos (hh : h ≤ 0) (hj : j ≤ 0) : a.Clear q h j w :=
  ⟨.nonpos hh, .nonpos hj⟩

lemma vanished {U : Cell} (m : q ∈ U) (zero : A.twistProj a.page U w = 0) :
    a.Clear q h j w :=
  ⟨.vanished m zero, .of m (by rw [zero]; exact .zero)⟩

lemma mono (g : a.Clear q h j w) (hh : h' ≤ h) (hj : j' ≤ j) :
    a.Clear q h' j' w :=
  ⟨g.full.mono hh, g.tint.mono le_rfl hj⟩

lemma join (g : a.Clear q h j w) (g' : a.Clear q h' j' w) :
    a.Clear q (max h h') (max j j') w := by
  constructor
  · cases max_choice h h' <;> rw [‹max _ _ = _›]
    exact g.full
    exact g'.full
  · cases max_choice j j' <;> rw [‹max _ _ = _›]
    exact g.tint
    exact g'.tint

lemma add (g : a.Clear q h j w) (g' : a.Clear q h j w') :
    a.Clear q h j (w+w') :=
  ⟨g.full.add g'.full, g.tint.add g'.tint⟩

lemma neg (g : a.Clear q h j w) : a.Clear q h j (-w) :=
  ⟨g.full.neg, g.tint.neg⟩

lemma sub (g : a.Clear q h j w) (g' : a.Clear q h j w') :
    a.Clear q h j (w-w') := by
  rw [sub_eq_add_neg]; exact g.add g'.neg

lemma move (g : a.Clear q h j (l.readK z)) (r : Listener.Moves (Base.plane u) l l') :
    a.Clear q (h - pitch u q) (j - pitch u q) (l'.readK z) := by
  constructor
  · intro _ b i k
    have d := g.full b i k
    rw [Listener.coeff_readK, Listener.readZ_eq] at d ⊢
    exact r.gDepth d
  · have d := g.tint
    rw [Listener.readK_eq] at d ⊢
    exact r.gTint d

lemma refine_listener (g : a.Clear q h j (l.readK z)) (r : l'.Refines l) :
    a.Clear q h j (l'.readK z) := by
  constructor
  · intro _ b i k
    have d := g.full b i k
    rw [Listener.coeff_readK, Listener.readZ_eq] at d ⊢
    exact r.gDepth d
  · have d := g.tint
    rw [Listener.readK_eq] at d ⊢
    exact r.gTint d

end BoxShape.Clear

namespace BoxShape

lemma persistent (z : D → 𝓞 K) (f : Plane → ℝ) :
    (a.gaze z f).Persistent := by
  intro _ _ _ _ r g
  filter_upwards [g] with q g
  rw [Listener.readK_eq] at g ⊢
  exact r.gTint g

lemma gaze_pull (f : Plane → ℝ) (z : D → 𝓞 K) (e : E → D) :
    (a.gaze z f).pull e = a.gaze (fun d => z (e d)) f := by
  apply Gaze.ext; simp [gaze]

lemma gaze_branch {f : Plane → ℝ} :
    a.gaze z f _ l ↔ a.Reads (l.readK z) 0 (.branch f) := by
  simp only [Reads, pitch_zero, Pi.zero_apply, sub_zero, Stain.branch_h, Stain.branch_j]
  exact ⟨fun g => g.mono fun _ t => ⟨.nonpos le_rfl,t⟩,
    fun g => g.mono fun _ t => t.tint⟩

namespace Reads

lemma linear : a.Reads w u (.linear u) :=
  .of_forall fun _ => .nonpos (sub_self _).le (sub_self _).le

lemma mono (g : a.Reads w u x) (hh : y.h ≤ᵐ[a.shell.μ] x.h) (hj : y.j ≤ᵐ[a.shell.μ] x.j) :
    a.Reads w u y := by
  filter_upwards [g,hh,hj] with q g hh hj
  exact g.mono (by gcongr) (by gcongr)

lemma join (g : a.Reads w u x) (g' : a.Reads w u y) : a.Reads w u (x.join y) := by
  filter_upwards [g,g'] with q g g'
  rw [Stain.join_h, Stain.join_j, ← max_sub_sub_right, ← max_sub_sub_right]
  exact g.join g'

lemma add (g : a.Reads w u x) (g' : a.Reads w' u x) : a.Reads (w+w') u x := by
  filter_upwards [g,g'] with q g g' using g.add g'

lemma neg (g : a.Reads w u x) : a.Reads (-w) u x :=
  Eventually.mono g fun _ g => g.neg

lemma sub (g : a.Reads w u x) (g' : a.Reads w' u x) : a.Reads (w-w') u x := by
  rw [sub_eq_add_neg]; exact g.add g'.neg

lemma meet_left (g : a.Reads w u x) (y : Stain) : a.Reads w u (x.meet y) :=
  g.mono (.of_forall fun _ => min_le_left ..) (.of_forall fun _ => min_le_left ..)

lemma meet_right (g : a.Reads w u x) (y : Stain) : a.Reads w u (y.meet x) :=
  g.mono (.of_forall fun _ => min_le_right ..) (.of_forall fun _ => min_le_right ..)

lemma shift (g : a.Reads w u x) (v) : a.Reads w (u+v) (x.shift v) := by
  simpa [Reads]

lemma refine_listener (g : a.Reads (l.readK z) u x) (r : l'.Refines l) :
    a.Reads (l'.readK z) u x := by
  filter_upwards [g] with q g using g.refine_listener r

lemma move (g : a.Reads (l.readK z) u x) (r : Listener.Moves (Base.plane (v-u)) l l') :
    a.Reads (l'.readK z) v x := by
  filter_upwards [g] with q g
  have h := g.move r
  rwa [pitch_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h

end Reads
end BoxShape

namespace Zoom

lemma Holds.zip_call {K : Type} [CommMonoidWithZero K] {N : Sort*}
    {Z : Zoom ι} {F : Reel ι K L} {x : ι → Point} {s : L → D} {r : L → E}
    (hs : Z.Holds F x s) (hr : Z.Holds F x r) (f : D → E → N) :
    Z.Holds F x (fun l => f (s l) (r l)) := by
  filter_upwards [hs,hr] with i hs hr
  exact fun _ _ h => congrArg₂ f (hs h) (hr h)

variable [Finite L] [Nonempty L] [Finite M] [Nonempty M]
  {Z : Zoom ι} {F G : Reel ι (CPlus p) L} {c : ι → Base} {s r : L → 𝓞 K}

namespace Bounds

lemma mic {s : L → D} {z : D → 𝓞 K} (g : Z.Bounds F c (fun l => z (s l)) a x)
    (h : Z.Holds F (locs (jog c u)) s) :
    a.Reads ((Z.mic F (jog c u) s).readK z) u x := by
  rw [mic_readK]; exact g.read (h.comp z)

lemma of (live : Z.Live F) (h : Z.Holds F (locs (jog c u)) s)
    (g : a.Reads ((Z.eval F (jog c u)).readK s) u x) :
    Z.Bounds F c s a x where
  live := live
  somewhere := ⟨_,h⟩
  read {v} h' := by
    have g' : a.Reads ((Z.mic F (jog c u) s).readK id) u x := by rw [mic_readK]; exact g
    have d := g'.move (v := v) (live.moves h h' (.of_forall fun i => by
      simp only [jog_apply]; abel))
    rw [mic_readK] at d; exact d

lemma of_mic {s : L → D} {z : D → 𝓞 K}
    (live : Z.Live F) (h : Z.Holds F (locs (jog c u)) s)
    (g : a.Reads ((Z.mic F (jog c u) s).readK z) u x) :
    Z.Bounds F c (fun l => z (s l)) a x := by
  rw [mic_readK] at g; exact .of live (h.comp z) g

lemma of_center (live : Z.Live F) (h : Z.Holds F (locs c) s)
    (g : a.Reads ((Z.eval F c).readK s) 0 x) :
    Z.Bounds F c s a x :=
  .of (u := 0) live (by simpa) (by rwa [jog_zero])

lemma linear (live : Z.Live F) (h : Z.Holds F (locs (jog c u)) s) :
    Z.Bounds F c s a (.linear u) :=
  .of live h .linear

lemma zero (live : Z.Live F) (h : Z.Holds F (locs c) s) :
    Z.Bounds F c s a 0 := by
  rw [← Stain.linear_zero]
  exact .linear live (by simpa)

lemma mono (g : Z.Bounds F c s a x)
    (hh : y.h ≤ᵐ[a.shell.μ] x.h) (hj : y.j ≤ᵐ[a.shell.μ] x.j) :
    Z.Bounds F c s a y :=
  ⟨g.live,g.somewhere,fun h => (g.read h).mono hh hj⟩

lemma join (g : Z.Bounds F c s a x) (g' : Z.Bounds F c s a y) :
    Z.Bounds F c s a (x.join y) :=
  ⟨g.live,g.somewhere,fun h => (g.read h).join (g'.read h)⟩

lemma add (g : Z.Bounds F c s a x) (g' : Z.Bounds F c r a x)
    (h : Z.Holds F (locs (jog c u)) s) (h' : Z.Holds F (locs (jog c u)) r) :
    Z.Bounds F c (s+r) a x := by
  refine of g.live (h.zip_call h' (· + ·)) ?_
  rw [map_add]
  exact (g.read h).add (g'.read h')

lemma neg (g : Z.Bounds F c s a x) : Z.Bounds F c (-s) a x := by
  obtain ⟨u,h⟩ := g.somewhere
  refine of g.live (h.comp Neg.neg) ?_
  rw [map_neg]
  exact (g.read h).neg

lemma sub (g : Z.Bounds F c s a x) (g' : Z.Bounds F c r a x)
    (h : Z.Holds F (locs (jog c u)) s) (h' : Z.Holds F (locs (jog c u)) r) :
    Z.Bounds F c (s-r) a x := by
  rw [sub_eq_add_neg]
  exact g.add g'.neg h (h'.comp Neg.neg)

lemma meet_left (g : Z.Bounds F c s a x) (y : Stain) : Z.Bounds F c s a (x.meet y) :=
  ⟨g.live,g.somewhere,fun h => (g.read h).meet_left _⟩

lemma meet_right (g : Z.Bounds F c s a x) (y : Stain) : Z.Bounds F c s a (y.meet x) :=
  ⟨g.live,g.somewhere,fun h => (g.read h).meet_right _⟩

lemma shift (g : Z.Bounds F (jog c u) s a x) :
    Z.Bounds F c s a (x.shift u) := by
  obtain ⟨v,h⟩ := g.somewhere
  have t := (g.read h).shift u
  rw [jog_jog] at h t
  exact .of g.live h t

lemma recenter (g : Z.Bounds F c s a x) (u) :
    Z.Bounds F (jog c u) s a (x.shift (-u)) :=
  .shift (by simpa)

lemma attach {d : ι → Base} {f : M → L} {G : Reel ι (CPlus p) M}
    (g : Z.Bounds F c s a x) (live : Z.Live G)
    (dvd : ∀ᶠ i in Z.ul, Reel.attach d f F i ∣ G i) :
    Z.Bounds G (c+d) (fun l => s (f l)) a x := by
  obtain ⟨u,h⟩ := g.somewhere
  have t := g.mic (z := id) h
  have h' := (h.attach d f).of_dvd dvd
  have ref := g.live.refines_attach live h dvd
  have e : jog c u + d = jog (c+d) u := by ext; simp [add_assoc]
  rw [e] at h' ref
  exact Bounds.of_mic (z := id) (s := s ∘ f) live h' (t.refine_listener ref)

lemma pull {f : M → L} {G : Reel ι (CPlus p) M}
    (g : Z.Bounds F c s a x) (live : Z.Live G)
    (dvd : ∀ᶠ i in Z.ul, Reel.pull f F i ∣ G i) :
    Z.Bounds G c (fun l => s (f l)) a x := by
  simpa using (g.attach (d := 0) (f := f) live (by rw [Reel.attach_zero]; exact dvd))

lemma of_dvd (g : Z.Bounds F c s a x) (live : Z.Live G) (dvd : ∀ᶠ i in Z.ul, F i ∣ G i) :
    Z.Bounds G c s a x :=
  g.pull (f := id) live (by simpa)

lemma dvd (g : Z.Bounds F c s a x) (live : Z.Live G) (dvd : F ∣ G) :
    Z.Bounds G c s a x :=
  g.of_dvd live (.of_forall fun _ => by obtain ⟨_,rfl⟩ := dvd; exact dvd_mul_right ..)

lemma mul (g : Z.Bounds F c s a x) (live : Z.Live (F*G)) :
    Z.Bounds (F*G) c s a x :=
  g.dvd live (dvd_mul_right ..)

end Bounds
end Zoom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
