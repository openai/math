module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Clef

/-!
# Unit-tile jump timing on the residue sheet
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

variable {p : ℕ} [Fact p.Prime]

open Studio Studio.Fabric DC

lemma JumpData.Dialogue.map
    {E : Point} {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    {φ : ScriptWord p →+* Module.End E.R X}
    {ψ : ScriptWord p →+* Module.End E.R Y}
    {J : JumpData p} {x y} (h : J.Dialogue φ x y)
    (f : X →ₗ[E.R] Y)
    (map : ∀ a x, f (φ a x) = ψ a (f x)) :
    J.Dialogue ψ (f x) (f y) := by
  intro w
  rw [← map, ← map,h w]

namespace Peal

variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {B : Spools E.R D} (v : Peal B p)
variable {M : Coef} (kill : ∀ x : M, p • x = 0) (hm : PPrimary p M)
variable {U : Sector p} {J : JumpData p} {z : Light p}
variable {a b d : ℝ}

include kill in
theorem dialogue (good : ∀ x ∈ U, J.Good v.t x)
    (eq : U.ind * Light.teich J.value = U.ind * z) (x) :
    J.Dialogue (v.word M) (v.beam hm U.ind x) (v.beam hm (U.ind*z) x) := by
  intro w
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, (v.comm hm _ _).eq,
    (v.comm hm (J.right _ * w) _).eq, map_mul (v.word M), map_mul (v.word M),
    ← mul_assoc,(v.flash hm).jump (B.sKill _ _ kill) J U good,eq,mul_assoc]

variable (V : Spot p)

abbrev inner (M) := ↥(sheet (B.F M) {V.stepper v.pin v.t} v.d)
abbrev shade (M) : ℝ → Submodule E.R (v.inner V M) := dusk (B.F M) _ v.ht v.d
abbrev innerWord (M) : ScriptWord p →+* Module.End E.R (v.inner V M) :=
  (v.A M).octave (v.cl M) (V.focus v.ht) v.d
abbrev hear : v.band M →ₗ[E.R] v.inner V M :=
  (peek (B.F M) v.pin v.ht V v.d).cycles 0

theorem hear_word (w x) : v.hear V (v.word M w x) = v.innerWord V M w (v.hear V x) :=
  (v.A M).octave_peek ..

theorem hear_deep {x} (hx : x ∈ v.deep M d) :
    v.hear V x ∈ v.shade V M d := by
  rw [deep,mem_dusk] at hx
  rw [shade,mem_dusk,hear,Hom.cycles_val]
  exact peek_head v.ht V hx

theorem hear_detect {x : v.band M}
    (h : ∀ f : Face p, ∃ V : Spot p, f ∈ V ∧ v.hear V x ∈ v.shade V M d) :
    x ∈ v.deep M d := by
  rw [deep,mem_dusk]
  by_contra hx
  obtain ⟨f,no⟩ := peek_detect v.ht (v.cl M) (x:=x.val) hx
  obtain ⟨V,hf,ok⟩ := h f
  rw [shade,mem_dusk,hear,Hom.cycles_val] at ok
  exact no V hf ok

theorem hear_spot (z x) :
    v.hear V (v.beam hm (V.sector.ind * z) x) = v.hear V (v.beam hm z x) := by
  rw [map_mul,Module.End.mul_apply,(v.flash hm).spot,hear_word]
  have r : v.innerWord V M (ScriptWord.bit V) = 1 :=
    (v.A M).octave_peek_bit_one v.ht V _ _ le_rfl
  rw [r,Module.End.one_apply]

include kill

theorem local_dialogue (good : ∀ x ∈ U, x.face ∈ V → J.Good v.t x)
    (eq : U.ind * Light.teich J.value = U.ind * z) (x) :
    J.Dialogue (v.innerWord V M)
      (v.hear V (v.beam hm U.ind x)) (v.hear V (v.beam hm (U.ind*z) x)) := by
  have h := (v.dialogue kill hm (J:=J) (z:=z) (U:=V.sector ⊓ U)
    (fun x hx => good x hx.2 hx.1)
    (by rw [Sector.ind_inf,mul_assoc,eq,mul_assoc]) x).map (v.hear V) (v.hear_word V)
  rw [Sector.ind_inf,mul_assoc, v.hear_spot, v.hear_spot] at h
  exact h

theorem clef_local (c : Clef U z v.t a b) (x) (f : Face p) :
    ∃ V : Spot p, f ∈ V ∧
      Gait v.t (v.shade V M) a b
        (v.hear V (v.beam hm U.ind x)) (v.hear V (v.beam hm (U.ind*z) x)) := by
  obtain ⟨V,hf,J,eq,s,g⟩ := c f
  have j := (v.A M).strings_jv v.ht (v.cl M) V (v.H.works v.i)
    ((v.H.horizon v.i M p V).solid v.hd)
  exact ⟨V,hf,s.gait j.toUnaryJet
    ((v.A M).octave_nib v.ht (v.cl M) V v.d) (v.local_dialogue kill hm V g eq x)⟩

theorem clef (c : Clef U z v.t a b) (x) :
    Gait v.t (v.deep M) a b (v.beam hm U.ind x) (v.beam hm U.ind (v.beam hm z x)) := by
  rw [← Module.End.mul_apply,← map_mul]
  constructor
  · intro d hd hx
    apply v.hear_detect
    intro f
    obtain ⟨V,h,g⟩ := v.clef_local kill hm c x f
    exact ⟨V,h,g.gain hd (v.hear_deep V hx)⟩
  · intro d hd hx
    apply v.hear_detect
    intro f
    obtain ⟨V,h,g⟩ := v.clef_local kill hm c x f
    exact ⟨V,h,g.toll hd (v.hear_deep V hx)⟩

omit kill in
theorem pieces {K : GField} {s : Finset ℝ} {x}
    (h : ∀ i : Slab p K s, v.beam hm i.tile.ind x ∈ v.deep M d) :
    x ∈ v.deep M d := by
  have hd : ∑ i : Slab p K s, v.beam hm i.tile.ind x ∈ v.deep M d :=
    Submodule.sum_mem _ (fun i _ => h i)
  rw [← LinearMap.sum_apply, ← map_sum, Slab.sum_ind,map_one,Module.End.one_apply] at hd
  exact hd

theorem approximate {z : Tone p} (h : Paced z a b) {ε} (he : 0 < ε) (x) :
    Gait v.t (v.deep M) (a-ε) (b+ε) x (v.beam hm (Light.lift z) x) := by
  obtain ⟨K,s,c⟩ := Clef.partition v.ht h he
  constructor
  · intro d hd hx
    exact v.pieces hm fun i => (v.clef kill hm (c i) x).gain hd (v.keep hm _ hx)
  · intro d hd hx
    exact v.pieces hm fun i => (v.clef kill hm (c i) x).toll hd (v.keep hm _ hx)

theorem residue_speed : v.Pacemaker M := by
  intro hm z a b h
  have s := v.stretch M
  constructor
  · intro d x hx
    apply s.freeze
    intro ε he
    have g := v.approximate kill hm h he x
    rw [add_sub_assoc]
    rcases le_total 0 d with hd|hd
    · exact g.gain hd hx
    · exact s.anti (add_le_add_left hd _) (g.gain le_rfl (by rw [s.all]; exact trivial))
  · intro d x hd hx
    apply s.freeze
    intro ε he
    rw [sub_sub]
    exact (v.approximate kill hm h he x).toll hd hx
