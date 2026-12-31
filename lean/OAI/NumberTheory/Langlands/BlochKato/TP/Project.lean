module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pins
public import OAI.NumberTheory.Langlands.BlochKato.TP.LocalLit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CRT.Duo

/-!
# Canonical place projectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}

namespace Local
variable (n : Pin →+o D)

/-- CRT for disjoint pins. -/
def Clear : Prop := ∀ a b : Pin, a ⊓ b = 0 → F.CRT (n a) (n b)

namespace Clear

variable {F n}

omit [IsOrderedAddMonoid D] in
theorem spot (h : Clear F n) {U V : Spot p} (hd : Disjoint U V)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    F.CRT (U.stepper n s) (V.stepper n t) := by
  refine h (U.tick s) (V.tick t) ?_
  ext x
  have hu : 0 ≤ U.tick s x := map_nonneg U.tick hs x
  have hv : 0 ≤ V.tick t x := map_nonneg V.tick ht x
  by_cases hx : x ∈ U.zone
  · have hy : x ∉ V.zone := Set.disjoint_left.mp (Spot.disjoint_zone hd) hx
    rw [Voice.inf_apply,Voice.zero_apply,V.tick_off hy,inf_eq_right.mpr hu]
  rw [Voice.inf_apply,Voice.zero_apply,U.tick_off hx,inf_eq_left.mpr hv]

end Clear

omit [IsOrderedAddMonoid D] in
theorem spot_sum (U : Spot p) (t) :
    U.stepper n t + Uᶜ.stepper n t = timer p n t := by
  rw [Spot.stepper_apply,Spot.stepper_apply,← map_add,
    ← Spot.tick_sup disjoint_compl_right,sup_compl_eq_top,timer_apply]

end Local

namespace Studio.Fabric

variable {F} {n : Pin →+o D}

theorem Seen.spot_mono {U V : Spot p} (s : F.Seen (U.stepper n) K d)
    (h : U ≤ V) : F.Seen (V.stepper n) K d := by
  obtain ⟨t,ht,i⟩ := s
  exact ⟨t,ht,(F.mono (sub_le_sub_left (Spot.stepper_mono h n ht) d)).trans i⟩

theorem Seen.timer {U : Spot p} (s : F.Seen (U.stepper n) K d) :
    F.Seen (Local.timer p n) K d :=
  s.spot_mono le_top

theorem To.add_cut (h : F.To K c L d) (le : c ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ a) :
    F.To (insert a K) c (insert b L) d := by
  refine ⟨h.w, ?_⟩
  rw [F.den_insert ha,F.den_insert hb]
  exact sup_le_sup (F.mono (sub_le_sub le hle)) h.den

omit [IsOrderedAddMonoid D] in
theorem To.back_cut (j : F.To (insert a K) d (insert b K) d)
    {x y : F.slot K d} (he : (F.cut K a d).f x = (F.cut K a d).f y) :
    (F.cut K b d).f x = (F.cut K b d).f y := by
  have := congrArg j.map.f he
  rw [cut, res, To.map_trans, To.map_trans] at this
  exact this

end Studio.Fabric

namespace Local.Clear
open Studio.Fabric

variable {F} {n : Pin →+o D}

def Piece (n : Pin →+o D) (U : Spot p) (t : ℝ) (x y : F.slot K d) : Prop :=
  (F.cut K (U.stepper n t) d).f y = (F.cut K (U.stepper n t) d).f x ∧
  (F.cut K (Uᶜ.stepper n t) d).f y = 0

theorem Piece.shorten (U : Spot p) (hs : 0 ≤ s) (hle : s ≤ t)
    {x y : F.slot K d} (pce : Piece n U t x y) : Piece n U s x y := by
  refine ⟨(F.shortenTo _ K d hs hle).back_cut pce.1,?_⟩
  simpa using (F.shortenTo (Uᶜ.stepper n) K d hs hle).back_cut
    (x:=y) (y:=0) (by rw [pce.2,map_zero])

variable (h : Clear F n)

include h

theorem spot_pair_ext (U : Spot p) (ht : 0 ≤ t)
    (short : F.w (d - timer p n t) ≤ F.den K d)
    {x y : F.slot K d}
    (ha : (F.cut K (U.stepper n t) d).f x = (F.cut K (U.stepper n t) d).f y)
    (hb : (F.cut K (Uᶜ.stepper n t) d).f x = (F.cut K (Uᶜ.stepper n t) d).f y) :
    x = y := by
  rw [← spot_sum n U t] at short
  exact (h.spot disjoint_compl_right ht ht).pair_ext short ha hb

theorem exists_proj (seen : F.Seen (timer p n) K d) (U : Spot p) :
    ∃ f : End (F.slot K d), ∀ t, 0 ≤ t → ∀ x, Piece n U t x (f.f x) := by
  obtain ⟨s,hs,i⟩ := seen
  have supply {t} (hle : s ≤ t) :
      ∃ f : End (F.slot K d), ∀ x, Piece n U t x (f.f x) := by
    have ht := hs.trans hle
    have crt := h.spot (U:=U) disjoint_compl_right ht ht
    have le : F.w (d - timer p n t) ≤ F.den K d :=
      (F.mono (sub_le_sub_left ((timer p n).monotone' hle) d)).trans i
    rw [← spot_sum n U t] at le
    exact ⟨_, fun x => crt.project_cut le x⟩
  obtain ⟨f,hf⟩ := supply le_rfl
  refine ⟨f,fun t ht x => ?_⟩
  obtain ⟨g,hg⟩ := supply (le_max_left s t)
  have k := Piece.shorten U hs (le_max_left s t) (hg x)
  have : f.f x = g.f x := h.spot_pair_ext U hs i
    ((hf x).1.trans k.1.symm) ((hf x).2.trans k.2.symm)
  rw [this]
  exact Piece.shorten U ht (le_max_right s t) (hg x)

/-- Projection to a place-sector, characterized by testing each finite cut. -/
def proj (seen : F.Seen (timer p n) K d) (U : Spot p) : End (F.slot K d) :=
  (h.exists_proj seen U).choose

theorem proj_cut (seen : F.Seen (timer p n) K d) (U : Spot p) (ht : 0 ≤ t) (x) :
    Piece n U t x ((h.proj seen U).f x) :=
  (h.exists_proj seen U).choose_spec t ht x

theorem eq_proj (seen : F.Seen (timer p n) K d) (U : Spot p) {x y : F.slot K d}
    (pce : ∀ t, 0 ≤ t → Piece n U t x y) : y = (h.proj seen U).f x := by
  obtain ⟨t,ht,i⟩ := _root_.id seen
  have j := h.proj_cut seen U ht x
  exact h.spot_pair_ext U ht i ((pce t ht).1.trans j.1.symm) ((pce t ht).2.trans j.2.symm)

theorem proj_inter {G : Fabric R D} (g : Clear G n)
    (src : F.Seen (timer p n) K c) (tgt : G.Seen (timer p n) L d)
    (f : F.slot K c →ₗ[R] G.slot L d)
    (hf : ∀ (U : Spot p) (t : ℝ), 0 ≤ t → ∀ x,
      (F.cut K (U.stepper n t) c).f x = 0 →
      (G.cut L (U.stepper n t) d).f (f x) = 0)
    (U : Spot p) (x) :
    f ((h.proj src U).f x) = (g.proj tgt U).f (f x) := by
  refine g.eq_proj tgt U (fun t ht => ?_)
  have j := h.proj_cut src U ht x
  refine ⟨?_,hf _ _ ht _ j.2⟩
  rw [← sub_eq_zero,← map_sub,← map_sub]
  exact hf U _ ht _ (by rw [map_sub,j.1,sub_self])

theorem proj_nat
    (src : F.Seen (timer p n) K c) (tgt : F.Seen (timer p n) L d)
    (le : c ≤ d) (j : F.To K c L d) (U : Spot p) (x) :
    j.map.f ((h.proj src U).f x) = (h.proj tgt U).f (j.map.f x) := by
  refine h.proj_inter h src tgt _ ?_ _ _
  intro V t ht x hx
  have nn := map_nonneg (V.stepper n) ht
  have eq := j.diamond (F.to_res (Set.subset_insert ..) d)
    (F.to_res (Set.subset_insert ..) c) (j.add_cut le nn nn le_rfl) x
  unfold cut res at hx ⊢
  rw [eq,hx,map_zero]

theorem proj_id (U : Spot p) (seen : F.Seen (U.stepper n) K d) :
    h.proj seen.timer U = 1 := by
  obtain ⟨t,ht,i⟩ := _root_.id seen
  have j : F.To (insert (U.stepper n t) K) d K d := by
    refine ⟨le_rfl, ?_⟩
    rw [F.den_insert (map_nonneg _ ht)]
    exact sup_le i le_rfl
  ext x
  have w := congrArg j.map.f (h.proj_cut seen.timer U ht x).1
  rw [cut,res,To.map_trans,To.map_self,To.map_trans,To.map_self] at w
  rw [w,Hom.one_f,LinearMap.id_apply]

theorem proj_compl (seen : F.Seen (timer p n) K d) (U : Spot p) :
    h.proj seen Uᶜ = 1 - h.proj seen U := by
  symm
  ext x
  rw [Hom.sub_f,LinearMap.sub_apply,Hom.one_f,LinearMap.id_apply]
  refine h.eq_proj seen _ (fun t ht => ?_)
  have j := h.proj_cut seen U ht x
  constructor
  · rw [map_sub,j.2,sub_zero]
  · rw [compl_compl,map_sub,j.1,sub_self]

theorem proj_zero (U : Spot p) (seen : F.Seen (Uᶜ.stepper n) K d) :
    h.proj seen.timer U = 0 := by
  have eq := h.proj_compl seen.timer Uᶜ
  rwa [compl_compl,h.proj_id Uᶜ seen,sub_self] at eq

theorem proj_mul_self (seen : F.Seen (timer p n) K d) (U : Spot p) :
    h.proj seen U * h.proj seen U = h.proj seen U := by
  ext x
  rw [Hom.mul_f,LinearMap.comp_apply]
  refine h.eq_proj seen _ (fun t ht => ?_)
  have j := h.proj_cut seen U ht ((h.proj seen U).f x)
  exact ⟨j.1.trans (h.proj_cut seen U ht x).1,j.2⟩
