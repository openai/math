module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationSystems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Spectrum

/-!
# Working on schemes

Once the paint is confined, there is no further twist from facet
to top. For Laurent, the top-face seat projector is an eye.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

variable {n : Node} {J : Finset ℝ} {m : Canvas J}

section
variable {C : Type*} [Category* C] [Abelian C] {L : Set ℝ}
  (V : Venue L C n) {X : Station n} {w : Fits m n L}

lemma turn_down {s s' : Finset ℝ} {x} (h : s ⊆ s') (c : Clear X s' x)
    {i j} (hi : i ∈ s) (hj : j ∈ s') :
    X.transport.turn s i i x = X.transport.turn s' i j x := by
  rw [X.transport_turn hi]
  by_cases hx : X.seat.Hit s x
  · rw [Seat.marker_hit _ hx]
    exact (c.turn (h hi) hj (c.hit (h hi) (hx.mono (by simpa)))).symm
  · rw [Seat.marker_miss _ hx]
    exact (Route.turn_miss _ _ _ (fun g => hx (g.mono h))).symm

@[reassoc]
lemma Plain.arr (hf : Plain X m) (s) :
    (X.transport.system V).map (w.arr s) ≫ (X.transport.split V w.sun).ι =
      (X.transport.split V (w.moon s)).ι ≫ (V.plain X.A).map (w.arr s) := by
  have h := (w.le s).1
  have i := (w.moon s).val.root_mem
  have j := w.sun.val.root_mem
  have e : X.transport.projector V (w.moon s) ≫ V.res (w.le s) X.A =
      X.transport.arrow V (w.le s) := by
    rw [Transport.projector,V.act_res _ (X.transport.label i i),Transport.arrow]
    congr 1
    exact V.act_ext _ ((X.transport.label i i).mono le_rfl h) (X.transport.label (h i) j)
      (fun x hx => turn_down h (hf _ x hx) i j)
  rw [Transport.map_ι,← e,IdemSplit.ι_e_assoc]

lemma Plain.test (hf : Plain X m) {Q : C} {p} (t : Test w (V.plain X.A) (Q:=Q) p) :
    Test w (X.transport.system V) ((X.transport.split V w.sun).ι ≫ p) := by
  intro s
  rw [hf.arr_assoc,t,comp_zero]

end

open P2 P4

variable {v : Place ℚ} (X : Station (.laur v))

structure Signal (i : ℝ) (U : Zones v) : Prop where
  hit (x : Paint) : sky v (x i) ∈ U ↔ X.seat.Hit {i} x

lemma signal (i : ℝ) : ∃ U, Signal X i U := by
  let f (x : Paint) := sky v (x i)
  let S := {x | X.seat.Hit {i} x}
  have pre : f ⁻¹' (f '' S) = S := by
    apply Set.Subset.antisymm _ (Set.subset_preimage_image _ _)
    rintro y ⟨x,hx,e⟩
    refine Seat.Hit.rel hx ⟨(x i)⁻¹ * y i, PlaceOver.smul_origin_eq_iff.mp ?_, ?_⟩
    · dsimp [f,sky] at e; rw [mul_smul,← e,inv_smul_smul]
    · simp [Node.Agree.laur_iff]
  have c : Continuous f := (continuous_paint i).smul continuous_const
  have q := c.isClosedMap.isQuotientMap c (by
    intro w; obtain ⟨g,rfl⟩ := sky_surjective v w; exact ⟨fun _ => g,rfl⟩)
  refine ⟨⟨f '' S,q.isClopen_preimage.mp ?_⟩,⟨fun x => Set.ext_iff.mp pre x⟩⟩
  rw [pre]
  simpa [S] using (X.seat.label_hit {i}).lc.isClopen_fiber True

variable {X} {i : ℝ} {U : Zones v}

lemma Signal.exists_mem (h : Signal X i U) : ∃ w, w ∈ U :=
  ⟨_, (h.hit (fun _ => X.seat.t)).mpr
    (Seat.hit_iff.mpr ⟨X.seat.t⁻¹,by simp,by simp⟩)⟩

lemma Signal.eye {C : Context} {a : Wheel C (.laur v)} (h : Signal X a.val.root U)
    (all : ∀ x, Good a.val x → X.seat.Hit {a.val.root} x → X.seat.Hit a.val.face x)
    (D : Sheet C) :
    X.transport.projector (D.venue _) a = (D.eye a.val X.A v U).mapL := by
  have i := a.val.root_mem
  rw [← D.act_spot _ _ _ a]
  refine D.act_ext _ (X.transport.label i i) (spot_label X.A v U i) (fun x hx => ?_)
  have e := (h.hit x).trans ⟨all x hx, (·.mono (by simpa))⟩
  rw [X.transport_turn i, Seat.marker,spot]
  dsimp only [sky] at e
  split
  · exact (ite_eq_left (e.mpr ‹_›)).symm
  · exact (ite_eq_right (mt e.mp ‹_›)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp
