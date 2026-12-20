module
import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.C08.Replace.Bridge
public import OAI.NumberTheory.BSD.C08.Pose.Root
public import OAI.NumberTheory.BSD.C03.Place.Defs
import OAI.NumberTheory.BSD.C03.Place.Local
public import OAI.NumberTheory.BSD.C03.TorsionStage

/-!
# Specializing interval comparisons: finite estimate

If the tops are close and the comparing isogeny specializes to an iso,
the bridge specializes up to small errors. Instead of assuming PP
preservation (not warranted), we also bound both projections' defects.

We follow the existential witnesses of the bridge, i.e. we look at
triples (a,x,y) where a presents x and f(a) presents y.
This cut specializes **into** the witness cut on reductions, via
the defining equations. They then have nearly equal lengths since
the original witness cut already had length close to the top length.
Consequently the reduced bridge lies approximately in the
specialization of the bridge, and both projections are almost onto.
-/

@[expose] public section
noncomputable section

open Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

variable {C : Stage} {A B X Y : C.Obj}
variable (P : A.Pose X) (Q : B.Pose Y) (f : A ⟶ₒ B)

/-- Bridge witnesses. -/
def triples : (A ×ₒ (X ×ₒ Y)).Cut :=
  (P.π ∘ₒ A.fst _ - P.ι ∘ₒ X.fst Y ∘ₒ A.snd _).ker ⊓
    (Q.π ∘ₒ f ∘ₒ A.fst _ - Q.ι ∘ₒ X.snd Y ∘ₒ A.snd _).ker

theorem mem_triples {p : A ×ₒ (X ×ₒ Y)} :
    p ∈ P.triples Q f ↔ P.Coin p.1 p.2.1 ∧ Q.Coin (f p.1) p.2.2 := by
  rw [triples, Cut.mem_inf, Hom.mem_ker, Hom.mem_ker, Hom.sub_apply,
    sub_eq_zero, Hom.sub_apply, sub_eq_zero]
  rfl

theorem snd_triples :
    (A.snd _).map (P.triples Q f) = P.bridge Q f := by
  ext p
  rw [Hom.mem_map, mem_bridge]
  simp only [mem_triples]
  exact ⟨by rintro ⟨_,h,rfl⟩; exact ⟨_,h⟩, fun ⟨a,h⟩ => ⟨(a,p),h,rfl⟩⟩

theorem fst_ker_triples :
    P.triples Q f ⊓ (A.fst _).ker = ⊥ := by
  refine le_bot_iff.mp ?_
  rintro ⟨a,x,y⟩ ⟨h,e⟩
  have : a = 0 := e
  subst a
  obtain ⟨hx,hy⟩ := (mem_triples ..).mp h
  refine Cut.mem_bot.mpr (Prod.ext rfl (Prod.ext (hx.unique ?_) (hy.unique ?_)))
  · simp [Coin]
  · simp [Coin]

theorem fst_triples :
    (A.fst _).map (P.triples Q f) = P.hi ⊓ f.comap Q.hi := by
  ext a
  rw [Hom.mem_map, Cut.mem_inf, Hom.mem_comap, mem_hi, mem_hi]
  simp only [mem_triples]
  exact ⟨by rintro ⟨_,⟨hp,hq⟩,rfl⟩; exact ⟨⟨_,hp⟩,_,hq⟩,
         fun ⟨⟨x,hx⟩,y,hy⟩ => ⟨(a,x,y),⟨hx,hy⟩,rfl⟩⟩

theorem len_triples :
    len P.hi - len (P.triples Q f) = gap (f.map P.hi) Q.hi := by
  rw [Hom.gap_map, gap_eq, ← fst_triples, Hom.len_map, gap_eq,
    fst_ker_triples, Cut.len_bot, sub_zero]

section
variable (s : Slice C) [s.Law]

private theorem shortfall (ha : s.ok A) (hx : s.ok X) (U : A.Cut) :
    s.wt X - s.len (P.part U) ≤ s.gap P.hi U := by
  have hb := s.ok_surj ha P.π P.surjective
  rw [← s.len_top hx, ← s.gap_of_ge le_top, ← P.part_pre ⊤]
  exact (s.gap_comap_le hx hb P.ι ..).trans (s.gap_map_le ha ..)

private theorem wt_triples (ha : s.ok A) (hx : s.ok X) (hy : s.ok Y) :
    s.len P.hi - s.len (P.triples Q f) = s.gap (f.map P.hi) Q.hi := by
  have ht := s.ok_prod ha (s.ok_prod hx hy)
  rw [s.gap_map ha, s.gap_eq, ← fst_triples, s.len_map ht, s.gap_eq,
    fst_ker_triples, s.len_bot, sub_zero]

private theorem shortfall_left (ha : s.ok A) (hx : s.ok X) :
    s.wt X - s.len ((X.fst Y).map (P.bridge Q f)) ≤ s.gap (f.map P.hi) Q.hi := by
  have h : (X.fst Y).map (P.bridge Q f) = P.part (f.comap Q.hi) := by
    simpa [pre_top] using left_bridge P Q f ⊤
  rw [h, s.gap_map ha]
  exact shortfall P s ha hx _

private theorem shortfall_right (hb : s.ok B) (hy : s.ok Y) :
    s.wt Y - s.len ((X.snd Y).map (P.bridge Q f)) ≤ s.gap Q.hi (f.map P.hi) := by
  have h : (X.snd Y).map (P.bridge Q f) = Q.part (f.map P.hi) := by
    simpa [pre_top] using right_bridge P Q f ⊤
  rw [h]
  exact shortfall Q s hb hy _
end
end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor] {B C X Y : A.Bundle}

namespace Place

/-- Local comparison of a relation by specializing it and rewriting reductions. -/
def bridgeSpecRel (v : A.Place) (t : ℝ) (X Y : A.Bundle)
    (r : (X.fiber ×ₒ Y.fiber).Cut) : (v.R t X ×ₒ v.R t Y).Cut :=
  ((v.red t).prodIso X.obj Y.obj).hom.map (v.spec t (X ×ᵦ Y) r)

private theorem spec_bot' (v : A.Place) (t : ℝ) (B : A.Bundle) :
    v.spec t B ⊥ = ⊥ := by
  apply A.bot_of_dlen (v.len_R _)
  rw [v.dlen_spec, Cut.len_bot, mul_zero]

private theorem spec_eq' (v : A.Place) (t : ℝ) {U : B.Cut} (f g : B ⟶ᵦ C)
    (h : ∀ x ∈ U, f.fiber x = g.fiber x) (y : B.obj) (hy : v.proj t B.obj y ∈ v.spec t B U) :
    v.proj t C.obj (f.obj y) = v.proj t C.obj (g.obj y) := by
  have z : (f - g).fiber.map U ≤ ⊥ := Hom.map_le.mpr fun x hx =>
    Cut.mem_bot.mpr (sub_eq_zero.mpr (h x hx))
  have e := Hom.map_le.mp (v.map_spec_le t _ z) hy
  rw [v.red_map_proj, spec_bot', Cut.mem_bot] at e
  change v.proj t C.obj (f.obj y - g.obj y) = 0 at e
  rwa [map_sub, sub_eq_zero] at e

end Place

namespace Bundle.Pose

variable (v : A.Place) (t : ℝ)
variable (P : B.Pose X) (Q : C.Pose Y) (f : B ⟶ᵦ C)
variable (p : (v.R t B).Pose (v.R t X)) (q : (v.R t C).Pose (v.R t Y))

/-- Data used on reducing a pose. -/
structure RedData : Prop where
  hi : p.hi = v.spec t B P.hi
  coin (a : B.obj) (x : X.obj) :
    v.proj t _ (P.π.obj a) = v.proj t _ (P.ι.obj x) →
      p.Coin (v.proj t B.obj a) (v.proj t X.obj x)

private abbrev e3 : v.R t (B ×ᵦ (X ×ᵦ Y)) ≅ₒ v.R t B ×ₒ (v.R t X ×ₒ v.R t Y) :=
  ((v.red t).prodIso B.obj (X.obj ×ₒ Y.obj)).trans
    ((Obj.Iso.refl _).prod ((v.red t).prodIso X.obj Y.obj))

private abbrev specialized : (v.R t B ×ₒ (v.R t X ×ₒ v.R t Y)).Cut :=
  (e3 v t).hom.map (v.spec t (B ×ᵦ (X ×ᵦ Y)) (P.fiber.triples Q.fiber f.fiber))

private theorem proj_e3 (a : B.obj) (x : X.obj) (y : Y.obj) :
    (e3 v t).hom (v.proj t (B ×ᵦ (X ×ᵦ Y)).obj (a,x,y)) =
      (v.proj t B.obj a, v.proj t X.obj x, v.proj t Y.obj y) := rfl

variable {v t P Q p q}
variable (hp : RedData v t P p) (hq : RedData v t Q q)

include hp hq in
private theorem special_le :
    specialized v t P Q f ≤ p.triples q ((v.red t).map f.obj) := by
  refine Obj.Hom.map_le.mpr ?_
  intro z hz
  obtain ⟨⟨a,x,y⟩,rfl⟩ := v.proj_surjective t _ z
  rw [proj_e3, Obj.Pose.mem_triples]
  refine ⟨hp.coin a x ?_, hq.coin (f.obj a) y ?_⟩
  · exact v.spec_eq' t
      (P.π ∘ᵦ B.fst (X ×ᵦ Y)) (P.ι ∘ᵦ X.fst Y ∘ᵦ B.snd _)
      (fun _ h => ((P.fiber.mem_triples Q.fiber f.fiber).mp h).1) (a,x,y) hz
  · exact v.spec_eq' t
      (Q.π ∘ᵦ f ∘ᵦ B.fst (X ×ᵦ Y)) (Q.ι ∘ᵦ X.snd Y ∘ᵦ B.snd _)
      (fun _ h => ((P.fiber.mem_triples Q.fiber f.fiber).mp h).2) (a,x,y) hz

variable (v t P Q)

private theorem special_snd :
    ((v.R t B).snd _).map (specialized v t P Q f) ≤
      v.bridgeSpecRel t X Y (P.fiber.bridge Q.fiber f.fiber) := by
  have h : (B.snd (X ×ᵦ Y)).fiber.map (P.fiber.triples Q.fiber f.fiber) ≤
      P.fiber.bridge Q.fiber f.fiber := (Obj.Pose.snd_triples ..).le
  refine Obj.Hom.map_le.mpr ?_
  intro x hx
  obtain ⟨w,hw,rfl⟩ := Obj.Hom.mem_map.mp hx
  have hi := Obj.Hom.map_le.mp (v.map_spec_le t _ h) hw
  exact Obj.Hom.mem_map.mpr ⟨_,hi,rfl⟩

variable {v t P Q}
include hp hq

/-- Local error budget splits into the missing witnesses
and the unbalanced top endpoints on the reduction. -/
private theorem budget :
    A.torSlice.gap (p.triples q ((v.red t).map f.obj)) (specialized v t P Q f) +
      A.torSlice.gap (((v.red t).map f.obj).map p.hi) q.hi =
        v.n * max t 0 * gap (f.fiber.map P.hi) Q.hi := by
  rw [A.torSlice.gap_of_ge (special_le f hp hq),
    ← Obj.Pose.wt_triples p q _ A.torSlice (v.vol_R ..) (v.vol_R ..) (v.vol_R ..),
    add_comm, sub_add_sub_cancel]
  unfold specialized
  rw [hp.hi, torSlice_len, torSlice_len, dlen_iso_map, Place.dlen_spec, Place.dlen_spec,
    ← mul_sub, ← fiber_hi P, ← fiber_hi Q, Obj.Pose.len_triples]

private theorem red_gap_le :
    A.torSlice.gap (((v.red t).map f.obj).map p.hi) q.hi ≤
      v.n * max t 0 * gap (f.fiber.map P.hi) Q.hi := by
  have hxy := A.torSlice.ok_prod (v.vol_R t X) (v.vol_R t Y)
  rw [← budget f hp hq]
  exact le_add_of_nonneg_left (A.torSlice.gap_nonneg (A.torSlice.ok_prod (v.vol_R ..) hxy) ..)

private theorem red_gap_rev_le (hf : Injective f.fiber)
    (hi : Injective ((v.red t).map f.obj)) :
    A.torSlice.gap q.hi (((v.red t).map f.obj).map p.hi) ≤
      v.n * max t 0 * gap Q.hi (f.fiber.map P.hi) := by
  rw [sub_eq_iff_eq_add'.mp (A.torSlice.gap_sub_rev ..),
      sub_eq_iff_eq_add'.mp (gap_sub_rev ..), mul_add]
  refine add_le_add (red_gap_le f hp hq) ?_
  rw [A.torSlice.len_map_of_injective (v.vol_R ..) _ hi, hp.hi, hq.hi,
      torSlice_len, torSlice_len, Place.dlen_spec, Place.dlen_spec, ← mul_sub,
      Obj.Hom.len_map_of_injective hf]

/-- Specialization of a bridge contains the reduced bridge, up to
error controlled by the upper endpoints. -/
theorem red_bridge_gap_le :
    A.torSlice.gap (p.bridge q ((v.red t).map f.obj))
        (v.bridgeSpecRel t X Y (P.fiber.bridge Q.fiber f.fiber)) ≤
      v.n * max t 0 * gap (f.fiber.map P.hi) Q.hi := by
  have hxy := A.torSlice.ok_prod (v.vol_R t X) (v.vol_R t Y)
  rw [← budget f hp hq, ← Obj.Pose.snd_triples]
  refine (A.torSlice.gap_anti_right hxy _ (special_snd v t P Q f)).trans ?_
  refine (A.torSlice.gap_map_le (A.torSlice.ok_prod (v.vol_R ..) hxy) ..).trans ?_
  exact le_add_of_nonneg_right (A.torSlice.gap_nonneg (v.vol_R ..) ..)

/-- Left projection is almost onto. -/
theorem red_bridge_left_le :
    A.torSlice.gap ⊤ (((v.R t X).fst _).map (p.bridge q ((v.red t).map f.obj))) ≤
      v.n * max t 0 * gap (f.fiber.map P.hi) Q.hi := by
  rw [A.torSlice.gap_of_ge le_top, A.torSlice.len_top (v.vol_R ..)]
  exact (Obj.Pose.shortfall_left _ _ _ A.torSlice (v.vol_R ..) (v.vol_R ..)).trans
    (red_gap_le f hp hq)

/-- Right projection is almost onto. -/
theorem red_bridge_right_le (hf : Injective f.fiber)
    (hi : Injective ((v.red t).map f.obj)) :
    A.torSlice.gap ⊤ (((v.R t X).snd _).map (p.bridge q ((v.red t).map f.obj))) ≤
      v.n * max t 0 * gap Q.hi (f.fiber.map P.hi) := by
  rw [A.torSlice.gap_of_ge le_top, A.torSlice.len_top (v.vol_R ..)]
  exact (Obj.Pose.shortfall_right _ _ _ A.torSlice (v.vol_R ..) (v.vol_R ..)).trans
    (red_gap_rev_le f hp hq hf hi)

end Bundle.Pose
end OAI.NumberTheory.BSD.AC
