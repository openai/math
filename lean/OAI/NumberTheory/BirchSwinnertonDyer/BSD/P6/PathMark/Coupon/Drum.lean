module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Tilt

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Coupon.Octave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Coupon.Cadence

/-!
# Sounding a chord: one exact cube per score
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

namespace Coupon
open Paint Aces

variable {n : ℕ}
variable {X U : QP ℚ} {e : U ⟶ X} {P : Fabric X → Prop}

variable {z : Choir X n} {g : X ⟶ X}

/-- Conditions under which the axes tensor gives an exact cube. -/
structure Solid (e : U ⟶ X) (P : Fabric X → Prop)
    (z : Choir X n) (g : X ⟶ X) : Prop where
  iso : IsIso g
  clear (y) : z.Clear (points (e ≫ g) y)
  good (c : Score n) (v : Tri n) :
    P (Tint.shade (slide g (z.scale c v)) (points g ⁻¹' z.D c v)).fabric

namespace Solid

variable (h : Solid e P z g) (c : Score n)

def vertex (v : Tri n) : Bolt e P :=
  Bolt.ofShade _ _ (h.good c v) (script v = ∅)
    ((z.closed_D _ _).preimage (points_cont g))
    (fun y => by
      rw [← map_one (re g)]
      exact reg_re (z.reg_one_scale _ _ (h.clear y)))
    (fun hv => by rw [z.full_D _ hv,Set.preimage_univ])
    (fun hv y => z.blank_D _ hv (h.clear y))

def arrow {v w} (a : v ≤ w) : h.vertex c v ⟶ h.vertex c w :=
  Tint.shadeMap (re g (z.label c v w))
    (Set.preimage_mono (z.anti_D _ a)) (fun _ => by
      rw [← map_div]
      exact reg_re (z.reg_label _ a _))

theorem read_arrow {v w} (a : v ≤ w) :
    Bolt.read (h.arrow c a) =
      mask (points g ⁻¹' z.D c w) * re g (z.label c v w) := rfl

/-- Exact cube functor. -/
def drum : Tri n ⥤ Bolt e P where
  obj := h.vertex c
  map a := h.arrow c a.le
  map_id _ := by
    apply Bolt.hom_ext
    rw [read_arrow, Bolt.read_id, Choir.label, phrase_self, map_one, mul_one]
    rfl
  map_comp a b := by
    apply Bolt.hom_ext
    rw [Bolt.read_comp, read_arrow, read_arrow, read_arrow]
    symm
    rw [mul_mul_mul_comm, mask_mul (Set.preimage_mono (z.anti_D _ b.le)), ← map_mul]
    simp only [Choir.label,phrase_mul _ a.le b.le]

theorem drum_base (v) :
    ((h.drum c).obj v).base =
      Tint.shade (slide g (z.scale c v)) (points g ⁻¹' z.D c v) := rfl

theorem drum_tag (v) : ((h.drum c).obj v).tag = tag U v := rfl

theorem drum_val {v w} (a : v ⟶ w) :
    Bolt.read ((h.drum c).map a) =
      mask (points g ⁻¹' z.D c w) * re g (z.label c v w) := rfl

theorem sharp : (Bolt.aces e P).Sharp (h.drum c) := by
  have := h.iso
  intro i f hf
  change (Bolt.aces e P).short ((h.drum c).map (f.map Peg.lm)) ((h.drum c).map (f.map Peg.mr))
  constructor
  · simp only [drum_val, drum_base]
    rw [z.D_l c hf, z.scale_r c hf,z.label_mr c hf,map_one,mul_one]
    have j := sears_re g (z.sears_lm c hf)
    rw [map_div] at j
    exact j.short ((z.closed_D _ _).preimage (points_cont g))
  · simp only [drum_val, drum_tag]
    refine tag_short hf _ ?_
    intro hv y
    rw [z.full_D _ hv,Set.preimage_univ,mask_univ,one_mul, Function.comp_apply]
    exact z.label_ne_lm c hf (h.clear y)

/-- The exact cube. -/
def tube : (Bolt.aces e P).Tube n := ⟨_,h.sharp c⟩

def tune := z.tune h.clear

include h in
private theorem re_bit (v) :
    re e (mask (points g ⁻¹' z.D c v)) = (tag U v).bit := by
  by_cases m : script v = ∅
  · rw [z.full_D _ m,Set.preimage_univ,mask_univ,map_one]
    exact (Tone.bit_lit m).symm
  · rw [Tone.bit_not (A := tag U v) m]
    exact funext fun y => mask_out (show points e y ∉ _ from z.blank_D _ m (h.clear y))

theorem rest_tube :
    ((Bolt.ok_rest e P).on n).obj (h.tube c) = cadence (swingAll h.tune c) := by
  refine Tube.ext (Tone.functor_ext (fun _ => Iff.rfl) ?_)
  intro v w a
  change re e (Bolt.read ((h.drum c).map a)) = _
  rw [drum_val,map_mul,h.re_bit,cadence_val]
  congr 1
  exact z.label_tune c h.clear v w

end Solid

/-! ### Face comparison -/

namespace Choir

variable (z : Choir X (n+1)) (i : Fin (n+1)) (b : Score n)
  {a : Peg} {s t : Seat}

theorem D_pluck (ha : a ≠ R) (v) :
    z.D (pluck i b s) ((pin i a).obj v) = z.D (pluck i b t) ((pin i a).obj v) := by
  ext x
  refine forall₂_congr fun j hj => ?_
  cases j using i.succAboveCases
  · simp [ha] at hj
  · simp [cut]

theorem scale_pluck (e : (z.o i).note s a = (z.o i).note t a) (v) :
    z.scale (pluck i b s) ((pin i a).obj v) = z.scale (pluck i b t) ((pin i a).obj v) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  cases j using i.succAboveCases <;> simp [e]

theorem label_pluck (v w) :
    z.label (pluck i b s) ((pin i a).obj v) ((pin i a).obj w) =
    z.label (pluck i b t) ((pin i a).obj v) ((pin i a).obj w) := by
  unfold label phrase
  refine Finset.prod_congr rfl fun j _ => ?_
  cases j using i.succAboveCases <;> simp

end Choir

namespace Solid

variable {z : Choir X (n+1)} (h : Solid e P z g)
  (i : Fin (n+1)) (a : Peg)

def rim (c : Score (n+1)) := ((Bolt.aces e P).face i a).obj (h.tube c)

variable {g' : X ⟶ X}

theorem rim_congr (h' : Solid e P z g') (c c' : Score (n+1))
    (eqBase : ∀ v, ((h.drum c).obj ((pin i a).obj v)).base =
      ((h'.drum c').obj ((pin i a).obj v)).base)
    (eqVal : ∀ v w (f : v ⟶ w),
      Bolt.read ((h.drum c).map ((pin i a).map f)) =
      Bolt.read ((h'.drum c').map ((pin i a).map f))) :
    h.rim i a c = h'.rim i a c' :=
  Tube.ext <| Bolt.functor_ext (fun v => Bolt.ext (eqBase v) rfl) (fun f => eqVal _ _ f)

theorem rim_pluck (b : Score n) {s t : Seat} (ha : a ≠ R)
    (eq : (z.o i).note s a = (z.o i).note t a) :
    h.rim i a (pluck i b s) = h.rim i a (pluck i b t) := by
  apply rim_congr
  · intro v
    rw [drum_base,drum_base,z.D_pluck (t:=t) i b ha,z.scale_pluck i b eq]
  · intro v w f
    rw [drum_val,drum_val,z.D_pluck (t:=t) i b ha,z.label_pluck (t:=t)]

theorem wind_rim (ha : a ≠ R) :
    wind (fun c => dot (h.rim i a c)) = 0 := by
  rw [wind_insert _ i]
  refine wind_zero _ fun b => ?_
  cases a with
  | L =>
    refine beat_vanish _ (Equiv.addRight 1) fun k =>
      congrArg dot (h.rim_pluck i L b ha ((z.o i).note_l_pair k))
  | M =>
    refine beat_vanish _ 1 fun k =>
      congrArg dot (h.rim_pluck i M b ha ((z.o i).note_m_pair k))
  | R => exact (ha rfl).elim

/-- Right face is unchanged under changing the spin by a
reflection simultaneous on the cut. -/
theorem rim_reflect (h' : Solid e P z g') (c : Score (n+1))
    (fix : ∀ x, points g x ∈ veil (z.cut c i) ∨ points g' x ∈ veil (z.cut c i) →
      points g x = points g' x) :
    h.rim i R c = h'.rim i R c := by
  let u (v) := (pin i R).obj v
  have same (v x) (m : points g x ∈ z.D c (u v) ∨ points g' x ∈ z.D c (u v)) :
      points g x = points g' x := by
    have hi : i ∈ script (u v) := pin_here ..
    exact fix _ (m.imp (fun k => k i hi) (fun k => k i hi))
  have d (v) : points g ⁻¹' z.D c ((pin i R).obj v) =
      points g' ⁻¹' z.D c ((pin i R).obj v) := by
    ext x
    rw [Set.mem_preimage,Set.mem_preimage]
    exact ⟨fun m => by rwa [←same v x (.inl m)], fun m => by rwa [same v x (.inr m)]⟩
  apply rim_congr
  · intro v
    rw [drum_base,drum_base,d v]
    apply Tint.shade_ext ((z.closed_D _ _).preimage (points_cont g'))
    intro x hx y hy
    rw [slide_val, slide_val,same v x (.inr hx),same v y (.inr hy)]
  · intro v w a
    rw [drum_val,drum_val,d w]
    funext x
    rw [Pi.mul_apply,Pi.mul_apply,re_val,re_val]
    by_cases hx : x ∈ points g' ⁻¹' z.D c ((pin i R).obj w)
    · rw [same w x (.inr hx)]
    · rw [mask_out hx,zero_mul,zero_mul]

end Solid

/-! ### The coupon -/

open BSD.P6.Esis.Edge

variable {G : Type*} [Group G] [Fintype G]

section
variable (χ : G →* ℤˣ) {A : Type*} [AddCommGroup A] [Module ℚ A]

theorem tilt_wind (f : G → Score n → A) :
    tilt χ (fun g => wind (f g)) = wind (fun c => tilt χ (fun g => f g c)) := by
  simp only [tilt,wind,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

private theorem tilt_zero_of {f : G → A} (r : G) (hr : χ r = -1) (h : ∀ g, f (r*g) = f g) :
    tilt χ f = 0 := by
  have t := tilt_mul χ r f
  rw [hr,tilt_congr χ h,Units.smul_def] at t
  have : (2:ℚ) • tilt χ f = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (by simpa using t)
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

end

/-- Conditions for octaves to play with negative reflections. -/
structure Concert (χ : G →* ℤˣ) (e : U ⟶ X) (P : Fabric X → Prop)
    (z : Choir X (n+1)) (spin : G → (X ⟶ X)) : Prop where
  mul (r g : G) : spin (r*g) = spin g ≫ spin r
  solid (g : G) : Solid e P z (spin g)
  mirror (i s) : ∃ r, r*r=1 ∧ χ r = -1 ∧
    ∀ x ∈ veil ((z.o i).cut s), points (spin r) x = x

namespace Concert

variable {χ : G →* ℤˣ} {z : Choir X (n+1)} {spin : G → (X ⟶ X)}
  (h : Concert χ e P z spin)

def raw : Free ((Bolt.aces e P).Tube (n+1)) :=
  tilt χ fun g => wind fun c => dot ((h.solid g).tube c)

theorem zero_aug : aug h.raw = 0 := by
  simp [raw,map_tilt,map_wind, wind_const,tilt_zero]

theorem right (i) (c : Score (n+1)) :
    tilt χ (fun g => dot ((h.solid g).rim i R c)) = 0 := by
  obtain ⟨r,hr,j,fix⟩ := h.mirror i (c i)
  apply tilt_zero_of _ r j
  intro g
  apply congrArg dot
  apply Solid.rim_reflect
  intro x m
  rcases m with m|m
  · calc
      _ = points (spin r) (points (spin (r*g)) x) := (fix _ m).symm
      _ = _ := by
        rw [←Function.comp_apply (f := points (spin r)), ←points_comp, ←h.mul,
          ← mul_assoc, hr, one_mul]
  · rw [h.mul]
    exact fix _ m

theorem faces : FlatFaces h.raw := by
  intro i a
  simp only [raw,map_tilt,map_wind,Free.map_dot]
  change tilt χ (fun g => wind (fun c => dot ((h.solid g).rim i a c))) = 0
  by_cases ha : a = R
  · subst a
    rw [tilt_wind]
    exact wind_zero _ (h.right i)
  · exact (tilt_congr χ (fun g => (h.solid g).wind_rim _ _ ha)).trans (tilt_zero χ)

/-- The coupon itself. -/
def slip : (Bolt.aces e P).Stamp (n+1) :=
  ⟨h.raw,h.zero_aug,h.faces⟩

def tune (g : G) : Fin (n+1) → Tune U := (h.solid g).tune

theorem rest_slip :
    (Bolt.ok_rest e P).post h.slip = tilt χ (fun g => melody (h.tune g)) := by
  apply (Aces.Stamp ..).subtype_injective
  rw [map_tilt]
  change Free.map _ h.raw = _
  rw [raw,map_tilt]
  refine tilt_congr χ fun g => ?_
  rw [map_wind,Submodule.subtype_apply,melody_val]
  refine wind_congr fun c => ?_
  rw [Free.map_dot,Solid.rest_tube]
  rfl

/-- On restriction the coupon realizes the signed average
of products of unit loops. -/
theorem realizes :
    (Bolt.ok_rest e P).map ((Bolt.aces e P).stamp h.slip) =
      tilt χ (fun g => (Tone.aces U).stamp (melody (h.tune g))) := by
  rw [OK.map_stamp, rest_slip,map_tilt]

end Concert
end Coupon


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
