module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Canvas

/-!
# Concatenate exact cubes

The functor `loom` concatenates the axes. A line parallel to any one axis is
short because only one factor varies along that line.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}
variable {m n k : ℕ}

theorem Line.project {q : Peg ⥤ Tri k} (f : Fin m → Fin k) (hf : Function.Injective f)
    (i) (h : Line (f i) q) : Line i (q ⋙ project f) where
  here a := h.here a
  there _ hj a b := h.there _ (fun e => hj (hf e)) a b

theorem Line.constant {i : Fin k} {q} (h : Line i q) (f : Fin m → Fin k)
    (hf : ∀ j, f j ≠ i) :
    ∃ x, q ⋙ Paint.project f = (Functor.const _).obj x :=
  ⟨(Paint.project f).obj (q.obj L), gridExt fun a j => h.there _ (hf j) a L⟩

theorem const_post {I T U : Type*} [Category* I] [Category* T] [Category* U] (x : T) (F : T ⥤ U) :
    (Functor.const I).obj x ⋙ F = (Functor.const I).obj (F.obj x) := by
  refine Functor.hext (fun _ => rfl) ?_
  intro a b f; apply heq_of_eq; exact F.map_id _

theorem sharp_sew (s : Split m n k) (X : A.Tube m) (Y : B.Tube n) :
    (A.duo B).Sharp (sew s X.val Y.val) := by
  have away (i j) : s.l i ≠ s.r j := by intro e; have g := congrArg Fin.val e; simp at g; omega
  intro i q h; rw [sew_pre]
  rcases s.either i with ⟨i,rfl⟩|⟨i,rfl⟩
  · obtain ⟨y,e⟩ := h.constant s.r (fun j => Ne.symm (away i j))
    rw [e, const_post]
    have hi : Function.Injective s.l := fun _ _ e => Fin.ext (congrArg (@Fin.val k) e)
    exact (sectL A B (Y.val.obj y)).trail (X.sharp (h.project _ hi i))
  · obtain ⟨x,e⟩ := h.constant s.l (fun j => away j i)
    rw [e, const_post]
    have hi : Function.Injective s.r := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
    exact (sectR A B (X.val.obj x)).trail (Y.sharp (h.project _ hi i))


def look (A : Aces C) (k) : Tri k ⥤ A.Tube k ⥤ C := plan (𝟭 (A.Tube k))

def watch (A : Aces C) (B : Aces D) (p : Tri k ⥤ Tri m) (q : Tri k ⥤ Tri n) :
    Tri k ⥤ A.Tube m × B.Tube n ⥤ C × D :=
  (p ⋙ look A m).prod' (q ⋙ look B n) ⋙ prodFunctor

def loom (A : Aces C) (B : Aces D) (s : Split m n k) :
    A.Tube m × B.Tube n ⥤ (A.duo B).Tube k :=
  mount _ (watch A B (project s.l) (project s.r)).flip
    (fun p => sharp_sew s p.1 p.2)

theorem loom_face_plan (A : Aces C) (B : Aces D) (s : Split m n (k+1)) (i a) :
    plan (loom A B s ⋙ (A.duo B).face i a) =
      watch A B (pin i a ⋙ project s.l) (pin i a ⋙ project s.r) := rfl

theorem loom_l (A : Aces C) (B : Aces D) (s : Split (m+1) n (k+1)) (i a) :
    loom A B s ⋙ (A.duo B).face (s.l i) a =
    (A.face i a).prod (𝟭 _) ⋙ loom A B s.downL := by
  apply plan_ext; rw [loom_face_plan, s.pin_ll, s.pin_lr]; rfl

theorem loom_r (A : Aces C) (B : Aces D) (s : Split m (n+1) (k+1)) (i a) :
    loom A B s ⋙ (A.duo B).face (s.r i) a =
    (𝟭 _).prod (B.face i a) ⋙ loom A B s.downR := by
  apply plan_ext; rw [loom_face_plan, s.pin_rl, s.pin_rr]; rfl

theorem loom_bare (A : Aces C) (B : Aces D) (s : Split 0 0 0) :
    A.bare.prod B.bare ⋙ loom A B s = (A.duo B).bare := rfl

theorem loom_plan (A : Aces C) (B : Aces D) (s : Split m n k) :
    plan (loom A B s) = watch A B (project s.l) (project s.r) := rfl

theorem loom_point_left (A : Aces C) (B : Aces D) (s : Split 0 k k) (X) :
    Prod.sectR (A.bare.obj X) _ ⋙ loom A B s = (sectR A B X).on k := by
  have hr : project (A := Peg) s.r = 𝟭 _ :=
    gridExt fun x i => congrArg x.c (Fin.ext (zero_add _))
  apply plan_ext
  change plan (loom A B s) ⋙ (Functor.whiskeringLeft ..).obj (Prod.sectR _ _) = _
  rw [loom_plan, hr]; rfl

theorem loom_point_right (A : Aces C) (B : Aces D) (s : Split k 0 k) (Y) :
    Prod.sectL _ (B.bare.obj Y) ⋙ loom A B s = (sectL A B Y).on k := rfl

variable {W : Type 1} [Category.{0} W] {H : Aces W}

theorem loom_prod (s : Split m n k) {F G} (hf : A.OK S F) (hg : B.OK H G) :
    loom A B s ⋙ (hf.prod hg).on k =
    (hf.on m).prod (hg.on n) ⋙ loom S H s := rfl

/-- External product in the bicomplex (no sign). -/
def weave (s : Split m n k) :
    Row (A.Tube m) →ₗ[ℚ] Row (B.Tube n) →ₗ[ℚ] Row ((A.duo B).Tube k) :=
  cross.compr₂ (push (loom A B s))

variable {d e : ℤ}

theorem weave_apply (s : Split m n k) (x : Row (A.Tube m)) (y : Row (B.Tube n)) :
    weave s x y = push (loom A B s) (cross x y) := rfl

theorem weave_l (s : Split (m+1) n (k+1)) (x : Row (A.Tube (m+1))) (y : Row (B.Tube n)) (i a) :
    push ((A.duo B).face (s.l i) a) (weave s x y) =
    weave s.downL (push (A.face i a) x) y := by
  rw [weave_apply, weave_apply, push_push, loom_l, ← push_push, ← cross_push, push_id]

theorem weave_r (s : Split m (n+1) (k+1)) (x : Row (A.Tube m)) (y : Row (B.Tube (n+1))) (i a) :
    push ((A.duo B).face (s.r i) a) (weave s x y) =
    weave s.downR x (push (B.face i a) y) := by
  rw [weave_apply, weave_apply, push_push, loom_r, ← push_push, ← cross_push, push_id]

theorem weave_nice (s : Split m n k) {x : Row (A.Tube m)} {y : Row (B.Tube n)}
    (hx : Nice d x) (hy : Nice e y) : Nice (d+e) (weave s x y) where
  grade := (hx.grade.cross hy.grade).push _
  cured := (hx.cured.cross hy.cured).push _
  side := by
    cases k
    · trivial
    intro i a ha
    rcases s.either i with ⟨i,rfl⟩|⟨i,rfl⟩
    · cases m
      · exact Fin.elim0 i
      · simp [weave_l, hx.side i a ha]
    · cases n
      · exact Fin.elim0 i
      · simp [weave_r, hy.side i a ha]

theorem bd_weave (s : Split m n k) {x : Row (A.Tube m)} (hx : At d x) (y : Row (B.Tube n)) :
    bd (weave s x y) = weave s (bd x) y + crimp d • weave s x (bd y) := by
  simp [weave_apply, ← push_bd, bd_cross hx]

end BSD.P6.PathMark.Aces
end
end

/-!
# External product on total complexes

In `cloth` we move the left vertical axes past the right horizontal axes. If
the respective degrees are d and k, the sign is (−1)^(d*k).
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}

variable {m n k : ℕ} {d e : ℤ}

/-- Sign, from vertical degree of left input and horizontal degree of right. -/
def hem (d : ℤ) (m n : ℕ) := (crimp (d-m)) ^ n

theorem split_index (i : Fin (k+1)) : Split i.val (k-i.val) k := ⟨by omega⟩

def cloth (d : ℤ) : A.Canvas →ₗ[ℚ] B.Canvas →ₗ[ℚ] (A.duo B).Canvas :=
  LinearMap.mk₂ ℚ (fun x y k =>
    ∑ i : Fin (k+1), hem d i.val (k-i.val) • weave (split_index i) (x _) (y _))
    (by intros; funext; simp [Finset.sum_add_distrib])
    (by intro c x y; funext; simp [Finset.smul_sum, smul_comm c])
    (by intros; funext; simp [Finset.sum_add_distrib])
    (by intro c x y; funext; simp [Finset.smul_sum, smul_comm c])

theorem cloth_apply (d : ℤ) (x : A.Canvas) (y : B.Canvas) (k) :
    cloth d x y k =
      ∑ i : Fin (k+1), hem d i.val (k-i.val) • weave (split_index i) (x _) (y _) := rfl


variable (d) in
theorem cloth_strip (s : Split m n k) (x : Row (A.Tube m)) (y : Row (B.Tube n)) :
    cloth d (strip m x) (strip n y) =
      hem d m n • strip k (weave s x y) := by
  funext l; rw [cloth_apply, Pi.smul_apply]
  have := s.eqn
  by_cases h : l=k
  · subst l
    have e : n = k-m := by omega
    subst n
    let i : Fin (k+1) := ⟨m,by omega⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j _ hj
      have : j.val ≠ m := fun e => hj (Fin.ext e)
      simp [this]
    · simp
  · rw [strip_away _ h, smul_zero]
    apply Finset.sum_eq_zero; intro i _
    by_cases g : i.val = m
    · have : l-i.val ≠ n := by omega
      simp [this]
    · simp [g]

theorem cloth_tone {x y} (hx : x ∈ A.tone d) (hy : y ∈ B.tone e) :
    cloth d x y ∈ (A.duo B).tone (d+e) := by
  intro k; rw [cloth_apply]
  apply (normed _ _ _).sum_mem
  intro i _
  have eq := (split_index i).eqn
  rw [show d+e-k = d - (i.val:ℤ) + (e - ((k-i.val : ℕ):ℤ)) by omega]
  exact (weave_nice _ (hx _) (hy _)).smul _

theorem crimp_balance (d : ℤ) (m : ℕ) : crimp (d-m) * sgn m = crimp d := by
  rw [← crimp_nat, ← crimp_add, sub_add_cancel]

theorem hem_down (d m n) : hem (d-1) m n = sgn n * hem d m n := by
  have : crimp (-1) = -1 := by simp [crimp]
  rw [hem, hem, show d - 1 - m = -1 + (d - m) by omega, crimp_add, mul_pow, this]
  rfl

theorem hem_l (d m n) : hem d (m+1) n = hem (d-1) m n := by
  rw [hem, hem, show d - ((m+1:ℕ):ℤ) = d - 1 - m by omega]

theorem hem_r (d m n) : hem d m (n+1) * sgn m = crimp d * hem d m n := by
  rw [hem, hem, pow_succ, mul_assoc, crimp_balance]; ac_rfl

def flap : {k : ℕ} → Row (A.Tube k) → Fin k → A.Canvas
  | 0, _, i => Fin.elim0 i
  | _+1, x, i => strip _ (push (A.face i M) x)

theorem δ_flap (x : Row (A.Tube m)) :
    δ (strip _ x) = sgn m • strip _ (bd x) + ∑ i, sgn i.val • flap x i := by
  cases m
  · simp [δ_strip_zero]
  · simp [δ_strip_succ, cut_apply, flap]

theorem flap_l (d : ℤ) (s : Split m n k) (x : Row (A.Tube m)) (y : Row (B.Tube n)) (i) :
    hem d m n • sgn (s.l i).val • flap (weave s x y) (s.l i) =
    sgn i.val • cloth (d-1) (flap x i) (strip _ y) := by
  cases m
  · exact Fin.elim0 i
  cases k
  · have := s.eqn; omega
  rw [flap, flap, cloth_strip _ s.downL, weave_l, hem_l, s.l_val, smul_comm]

theorem flap_r (d : ℤ) (s : Split m n k) (x : Row (A.Tube m)) (y : Row (B.Tube n)) (i) :
    hem d m n • sgn (s.r i).val • flap (weave s x y) (s.r i) =
    crimp d • sgn i.val • cloth d (strip _ x) (flap y i) := by
  cases n
  · exact Fin.elim0 i
  cases k
  · have := s.eqn; omega
  rw [flap, flap, cloth_strip _ s.downR, weave_r, s.r_val, sgn_add, mul_smul,
    smul_smul, hem_r, mul_smul]
  rw [smul_comm (hem ..) (sgn _)]

theorem δ_cloth_strip {x : Row (A.Tube m)} (hx : At (d-m) x) (y : Row (B.Tube n)) :
    δ (cloth d (strip _ x) (strip _ y)) =
    cloth (d-1) (δ (strip _ x)) (strip _ y) + crimp d • cloth d (strip _ x) (δ (strip _ y)) := by
  let s := Split.std m n
  rw [cloth_strip _ s, map_smul, δ_flap, s.sum, δ_flap, δ_flap]
  simp only [smul_add, Finset.smul_sum, flap_l, flap_r, map_add, map_sum,
    map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  conv_rhs => rw [add_add_add_comm]
  congr 1
  rw [bd_weave s hx, cloth_strip _ s, cloth_strip _ s, map_add, map_smul, smul_add, smul_add]
  simp only [smul_smul, sgn_add, hem_down]
  congr 2
  · ac_rfl
  · rw [← crimp_balance d m]; ac_rfl

theorem δ_cloth {x y} (hx : x ∈ A.tone d) (hy : y ∈ B.tone e) :
    δ (cloth d x y) = cloth (d-1) (δ x) y + crimp d • cloth d x (δ y) := by
  refine tone_ind hx ?_ (by simp) ?_
  · intro m u hu
    refine tone_ind hy (fun _ _ _ => δ_cloth_strip hu.grade _) (by simp) ?_
    intro y y' h g; simp [h,g]; exact add_add_add_comm ..
  · intro x x' h g; simp [h,g]; exact add_add_add_comm ..

theorem cloth_lap {x y} (hx : x ∈ A.lap d) (hy : y ∈ B.lap e) :
    cloth d x y ∈ (A.duo B).lap (d+e) := by
  rw [mem_lap] at *
  refine ⟨cloth_tone hx.1 hy.1, ?_⟩
  rw [δ_cloth hx.1 hy.1, hx.2, hy.2]; simp

variable {f : ℤ}

theorem cloth_lap' (h : d+e=f) {x y} (hx : x ∈ A.lap d) (hy : y ∈ B.lap e) :
    cloth d x y ∈ (A.duo B).lap f := h ▸ cloth_lap hx hy

/-- External product in K. -/
def knot (h : d+e=f) : A.K d →ₗ[ℚ] B.K e →ₗ[ℚ] (A.duo B).K f :=
  (A.tank _).pair (B.tank _) ((A.duo B).tank _) (cloth d)
    (fun _ hx _ hy => cloth_lap' h hx hy)
    (by
      rintro _ ⟨x,hx,rfl⟩ y hy
      obtain ⟨hy,ey⟩ := mem_lap.mp hy
      refine ⟨cloth (d+1) x y, ?_, ?_⟩
      · rw [show f+1=d+1+e by omega]
        exact cloth_tone hx hy
      · rw [δ_cloth hx hy, ey]; simp)
    (by
      rintro x hx _ ⟨y,hy,rfl⟩
      obtain ⟨hx,ex⟩ := mem_lap.mp hx
      refine ⟨crimp d • cloth d x y, ?_, ?_⟩
      · rw [show f+1=d+(e+1) by omega]
        exact Submodule.smul_mem _ _ (cloth_tone hx hy)
      · rw [map_smul, δ_cloth hx hy, ex]; simp [smul_smul])

@[simp] theorem knot_ink (h : d+e=f) (x : A.lap d) (y : B.lap e) :
    knot h (ink x) (ink y) = ink ⟨cloth d x y, cloth_lap' h x.property y.property⟩ := rfl

variable {W : Type 1} [Category.{0} W] {H : Aces W}

theorem cloth_draft (d : ℤ) {F G} (hf : A.OK S F) (hg : B.OK H G) (x y) :
    cloth d (hf.draft x) (hg.draft y) = (hf.prod hg).draft (cloth d x y) := by
  funext k
  simp only [OK.draft_apply, cloth_apply, weave_apply, map_sum, map_smul, cross_push, push_push]
  rfl

theorem knot_map (h : d+e=f) {F G} (hf : A.OK S F) (hg : B.OK H G) (x : A.K d) (y : B.K e) :
    knot h (hf.map x) (hg.map y) = (hf.prod hg).map (knot h x y) := by
  obtain ⟨x,rfl⟩ := ink_rep x; obtain ⟨y,rfl⟩ := ink_rep y
  simp [cloth_draft]

/-- Product via a functor separately preserving shorts. -/
def OK.tex {F} (hf : (A.duo B).OK S F) (h : d+e=f) :
    A.K d →ₗ[ℚ] B.K e →ₗ[ℚ] S.K f := (knot h).compr₂ hf.map

theorem OK.tex_apply {F} (hf : (A.duo B).OK S F) (h : d+e=f) (x y) :
    hf.tex h x y = hf.map (knot h x y) := rfl

end BSD.P6.PathMark.Aces
end
end

end OAI.NumberTheory.BirchSwinnertonDyer
