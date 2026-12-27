module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Two
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

open Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B C D : Submodule F V} {x y : V} {w u : List V} {e : V ≃ₗ[F] V}
variable {f g : Two V} {i r b : List V} {k : ℕ}

/-- Complementary over A in B. -/
structure Frame (A B D C : Submodule F V) : Prop where
  inf : D ⊓ C = A
  sup : D ⊔ C = B

namespace Frame
variable (P : Frame A B D C)
include P

lemma symm : Frame A B C D := ⟨(inf_comm ..).trans P.inf, (sup_comm ..).trans P.sup⟩

lemma left : D ≤ B := le_sup_left.trans P.sup.le
lemma right : C ≤ B := P.symm.left
lemma sub_left : A ≤ D := P.inf.ge.trans inf_le_left
lemma sub_right : A ≤ C := P.symm.sub_left

lemma rank_eq [FiniteDimensional F V] : rank B + rank A = rank D + rank C := by
  rw [← P.inf, ← P.sup]
  exact rank_sup_inf _ _

lemma outside (hr : Valid A D r) (x : V) (hx : x ∈ r) : x ∉ C :=
  fun hc ↦ (hr x hx).2 (P.inf.le ⟨(hr x hx).1,hc⟩)

lemma valid (hr : Valid A D r) (hi : Valid A C i) : Valid A B (r ++ i) :=
  (hr.mono_right P.left).append (hi.mono_right P.right)

lemma covers {S : Submodule F V} (hs : A ≤ S) (hs' : S ≤ D) (h : B ≤ S ⊔ C) : D ≤ S := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (h (P.left hx))
  have hz' : z ∈ D := by simpa using D.sub_mem hx (hs' hy)
  exact S.add_mem hy (hs (P.inf.le ⟨hz', hz⟩))

lemma spans (hr : Valid A D r) (hi : Valid A C i) (t : Tight A B (r ++ i) b) :
    span A i = C := by
  have h := hi.span_le P.sub_right
  refine le_antisymm h (P.symm.covers (le_span ..) h (t.full.trans ?_))
  rw [span_append_sup, sup_comm]
  exact sup_le_sup le_rfl (hr.span_le P.sub_left)

lemma dense (hr : Valid A D r) (hi : Valid A C i) (hb : Valid A C b) (t : Tight A B (r ++ i) b) :
    Dense A D r := by
  refine ⟨(P.symm.spans hi hr (t.perm List.perm_append_comm)).ge, ?_⟩
  intro v tv
  refine P.covers (le_span ..) ((hr.face tv).span_le P.sub_left)
    ((t.faces (tv.append_right _)).trans ?_)
  rw [span_append_sup, sup_assoc]
  exact sup_le_sup le_rfl (sup_le (hi.span_le P.sub_right) (hb.span_le P.sub_right))

end Frame

lemma Face.unappend {X : Type} {w r i : List X} (t : Face w (r ++ i)) :
    (∃ u, Face u r ∧ w = u ++ i) ∨ (∃ u, Face u i ∧ w = r ++ u) := by
  induction r generalizing w with
  | nil => exact Or.inr ⟨_,t,rfl⟩
  | cons x r ih =>
    rw [List.cons_append] at t
    rcases t.uncons with rfl|⟨v,tv,rfl⟩
    · exact Or.inl ⟨_,.head ..,rfl⟩
    rcases ih tv with ⟨u,tu,rfl⟩|⟨u,tu,rfl⟩
    · exact Or.inl ⟨_,tu.cons x,rfl⟩
    · exact Or.inr ⟨_,tu,rfl⟩

lemma Frame.tight (P : Frame A B D C) (hr : Dense A D r) (hi : span A i = C)
    (hb : span A b = C) : Tight A B (r ++ i) b := by
  constructor
  · rw [span_append_sup, hi]
    exact P.sup.ge.trans (sup_le_sup hr.full le_rfl)
  · intro w t
    rw [hb]
    refine P.sup.ge.trans (sup_le_sup ?_ le_rfl)
    rcases t.unappend with ⟨u,tu,rfl⟩|⟨u,tu,rfl⟩
    · rw [span_append_sup]
      exact (hr.faces tu).trans le_sup_left
    · rw [span_append_sup]
      exact hr.full.trans le_sup_left

@[simp]
lemma frame_image : Frame (image e A) (image e B) (image e D) (image e C) ↔ Frame A B D C := by
  constructor
  · rintro ⟨h,h'⟩
    rw [← image_inf, image_inj] at h
    rw [← image_sup, image_inj] at h'
    exact ⟨h,h'⟩
  · rintro ⟨rfl,rfl⟩
    rw [image_inf,image_sup]
    exact ⟨rfl,rfl⟩

lemma frame_map (he : Fix e A) (he' : image e B = B) :
    Frame A B (image e D) (image e C) ↔ Frame A B D C := by
  simpa only [he.image, he'] using (frame_image (A:=A) (B:=B) (C:=C) (D:=D) (e:=e))

def slice (f : Two V) (i b r : List V) : ℚ := f (r ++ i) b

section
variable [FiniteDimensional F V] (P : Frame A B D C)
include P

lemma Frame.modify (he : Fix e A) (he' : image e D = D) :
    ∃ d : V ≃ₗ[F] V, Fix d A ∧ image d B = B ∧
      (∀ ⦃r⦄, Valid A D r → r.map d = r.map e) ∧ (∀ ⦃i⦄, Valid A C i → i.map d = i) := by
  obtain ⟨d,h,h'⟩ := patch he he' P.inf
  refine ⟨d, h'.mono P.sub_right, ?_, ?_, ?_⟩
  · rw [← P.sup, image_sup, image_congr h, he', h'.image]
  · exact fun _ hr ↦ List.map_inj_left.mpr fun x hx ↦ h x (hr x hx).1
  · exact fun _ hi ↦ (fix_span.mp (h'.mono (hi.span_le P.sub_right))).2

lemma Small.sliced (h : Small A B f) (hi : Valid A C i) (hb : Valid A C b) :
    Reduced A D (slice f i b) := by
  refine ⟨?_, (h.alt b).append_right i, ?_⟩
  · intro e he he' r hr
    obtain ⟨d,hd,hd',h₁,h₂⟩ := P.modify he he'
    have t := h.inv hd hd' (P.valid hr hi) (hb.mono_right P.right)
    rw [List.map_append, h₁ hr, h₂ hi, h₂ hb] at t
    exact t
  · exact fun r hr n ↦ P.dense hr hi hb (h.support (P.valid hr hi) (hb.mono_right P.right) n)

lemma Small.slice_map (h : Small A B f) (he : Fix e A) (he' : image e C = C)
    (hi : Valid A C i) (hb : Valid A C b) (hr : Valid A D r) :
    slice f (i.map e) (b.map e) r = slice f i b r := by
  obtain ⟨d,hd,hd',h₁,h₂⟩ := P.symm.modify he he'
  have t := h.inv hd hd' (P.valid hr hi) (hb.mono_right P.right)
  rw [List.map_append, h₂ hr, h₁ hi, h₁ hb] at t
  exact t

end

lemma Small.slice_zero (h : Small A B f) (P : Frame A B D C)
    (hi : Valid A C i) (hb : Valid A C b) (n : span A i ≠ C) (hr : Valid A D r) :
    slice f i b r = 0 :=
  byContradiction fun ne ↦ n (P.spans hr hi (h.support (P.valid hr hi) (hb.mono_right P.right) ne))

lemma Frame.inside (P : Frame A B D C) (hr : Valid A D r) (hi : Valid A C i)
    (hb : Valid A C b) (t : Tight A B (r ++ i) b) : Tight A C i b := by
  refine ⟨(P.spans hr hi t).ge, ?_⟩
  intro v tv
  refine P.symm.covers ((le_span _ _).trans le_sup_left)
    (sup_le ((hi.face tv).span_le P.sub_right) (hb.span_le P.sub_right))
    ((t.faces (tv.append_left r)).trans ?_)
  rw [span_append_sup, sup_assoc, sup_comm]
  exact sup_le_sup le_rfl (hr.span_le P.sub_left)

/-- Evaluate the outside residual with the inside words as parameters. This leaves a
total cochain on the inside, giving (on valid pairs) a signed chain map. -/
def shadow (A D : Submodule F V) (r : List V) (f : Two V) : Two V :=
  fun i b ↦ residual A D r (slice f i b)

lemma sliced_swap (h : Small A B f) (b l : List V) (x y : V) (u : List V) :
    slice f (l ++ x :: y :: u) b = -slice f (l ++ y :: x :: u) b :=
  funext fun r ↦ (h.alt b).append_left r l x y u

omit [AddCommGroup V] in
lemma tot_append (f : Two V) (r i b : List V) :
    tot f (r ++ i) b =
      δ (slice f i b) r + (-1)^r.length * tot (fun u v ↦ slice f u v r) i b := by
  unfold tot slice
  rw [δ_append, List.length_append, pow_add]
  ring

omit [AddCommGroup V] in
lemma tot_functional (f : Two V) (R : (List V → ℚ) →ₗ[ℚ] ℚ) (i b : List V) :
    tot (fun u v ↦ R (slice f u v)) i b = R (fun r ↦ tot (fun u v ↦ slice f u v r) i b) := by
  unfold tot
  rw [δ_functional, δ_functional, ← smul_eq_mul, ← map_smul, ← map_add]
  rfl

variable [FiniteDimensional F V]

lemma Small.shadowed (h : Small A B f) (P : Frame A B D C) (hr : Valid A D r) :
    Small A C (shadow A D r f) := by
  constructor
  · intro e he he' i b hi hb
    exact residual_congr hr (fun _ hw _ ↦ h.slice_map P he he' hi hb hw)
  · intro b l x y u
    dsimp only [shadow]
    rw [sliced_swap h, map_neg]
  intro i b hi hb n
  by_contra ne
  refine n (residual_zero hr ?_)
  intro w hw _
  by_contra nz
  exact ne (P.inside hw hi hb (h.support (P.valid hw hi) (hb.mono_right P.right) nz))

lemma Small.shadow_tot (h : Small A B f) (P : Frame A B D C) (hr : Valid A D r)
    (hi : Valid A C i) (hb : Valid A C b) :
    shadow A D r (tot f) i b = (-1)^r.length * tot (shadow A D r f) i b := by
  unfold shadow
  rw [tot_functional, ← smul_eq_mul, ← map_smul]
  conv_rhs =>
    rw [← zero_add (residual A D r _), ← residual_δ hr (h.sliced P hi hb), ← map_add]
  refine residual_congr hr ?_
  intro w _ l
  rw [← l]
  exact tot_append ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
