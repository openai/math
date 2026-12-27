module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.BlockKernel

/-! Permuting copies of a bundle independently by location. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
open BSD.H
open Equiv


section
variable {P B K : Type} (b : Box P)

/-- Arbitrarily splice the coordinates of the members of a family. -/
lemma exists_splice (x : P → b.I) (x₀ : b.I) :
    ∃ i, ∀ p, b.fmt.agrees p i (x p) := by
  have : Nonempty b.I := ⟨x₀⟩
  obtain ⟨i,hi⟩ := b.fmt.surject b.support.finite_toSet
    (fun p => b.fmt.coord p (x p))
  refine ⟨i,fun p => ?_⟩
  by_cases hp : p ∈ b.support
  · exact b.fmt.coord_eq.mp (congrFun hi ⟨p,hp⟩)
  · exact b.on_support p hp _ _

def play (g : P → Perm B) (x : B → b.I) (j : B) : b.I :=
  (exists_splice b (fun p => x (g p j)) (x j)).choose

lemma play_at (g : P → Perm B) (x : B → b.I) (j : B) (p : P) :
    b.fmt.agrees p (play b g x j) (x (g p j)) :=
  (exists_splice b (fun p => x (g p j)) (x j)).choose_spec p

lemma play_inv (g : P → Perm B) (x : B → b.I) :
    play b (fun p => (g p).symm) (play b g x) = x := by
  funext j
  refine b.fmt.sep fun p => b.fmt.trans (play_at ..) ?_
  simpa only [apply_symm_apply] using play_at b g x ((g p).symm j) p

def playPerm (g : P → Perm B) : Perm (B → b.I) where
  toFun := play b g
  invFun := play b (fun p => (g p).symm)
  left_inv := play_inv b g
  right_inv := play_inv b (fun p => (g p).symm)

lemma play_prod (c : Box P) (g : P → Perm B) (x : B → (b.prod c).I) (j) :
    play (b.prod c) g x j =
      (play b g (fun j => (x j).1) j, play c g (fun j => (x j).2) j) :=
  (b.prod c).fmt.sep fun p => (b.prod c).fmt.trans (play_at ..)
    ((b.prod c).fmt.symm ⟨play_at b g (fun j => (x j).1) j p,
      play_at c g (fun j => (x j).2) j p⟩)

lemma play_single (g : P → Perm B) {s} (hb : b.On s) (π : Perm B)
    (hg : ∀ p ∈ s, g p = π) (x : B → b.I) (j) :
    play b g x j = x (π j) := by
  apply b.fmt.sep; intro p
  by_cases hp : p ∈ s
  · rw [← hg p hp]; exact play_at ..
  · exact hb p hp _ _

variable [Field K] [Fintype B]

lemma play_invariant (g : P → Perm B) {u : b.I → K} (hu : b.fmt.Sep u)
    (x : B → b.I) :
    ∏ j, u (play b g x j) = ∏ j, u (x j) := by
  by_cases h : ∃ i₀, u i₀ ≠ 0
  · obtain ⟨i₀,h₀⟩ := h
    let f (p : P) (i : b.I) := (u i₀)⁻¹ * u (b.fmt.mix {p} i i₀)
    have e : u = fun i => u i₀ * ∏ p ∈ b.support, f p i :=
      funext fun _ => hu.factor i₀ h₀ _ _ (fun _ hp => b.on_support _ hp _ _)
    rw [e]
    dsimp only
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    conv_rhs => rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ => Fintype.prod_equiv (g p) _ _ fun j => ?_
    exact congrArg (fun i => (u i₀)⁻¹ * u i)
      (b.fmt.local_shot p i₀ (play_at b g x j p))
  push Not at h
  simp [h]

variable {b} {a c : Box P}

lemma act_many {a c : B → Box P} (k : ∀ j, Ker (a j) (c j) K)
    (u : ∀ j, (a j).I → K) (y) :
    (Ker.pi k).act (fun i => ∏ j, u j (i j)) y =
      ∏ j, (k j).act (u j) (y j) := by
  simpa only [finprod_eq_prod_of_fintype] using Ker.pi_act k u y

lemma act_play (g : P → Perm B) (k : Ker a c K) (u : a.I → K) (y) :
    (Ker.pi (fun _ : B => k)).act
        (fun x => ∏ j, u (play a g x j)) y =
      ∏ j, k.act u (play c g y j) := by
  rw [← act_many (fun _ => k) (fun _ => u) (play c g y)]
  rw [Ker.act_apply, Ker.act_apply]
  refine finsum_eq_of_bijective (play a g) (playPerm a g).bijective fun x => ?_
  rw [Ker.pi_val, Ker.pi_val, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  congr 1
  simpa only [play_prod] using
    (play_invariant (a.prod c) g k.sep (fun j => (x j, y j))).symm

lemma act_row (k : Ker a c K) (u : (b.prod a).I → K) (w : b.I) (y) :
    ((Ker.id b K).prod k).act u (w,y) = k.act (fun x => u (w,x)) y := by
  classical
  let := Fintype.ofFinite a.I
  let := Fintype.ofFinite b.I
  rw [Ker.act_apply, Ker.act_apply]
  change (∑ᶠ i : b.I × a.I, u i * _) = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, finsum_eq_sum_of_fintype]
  simp only [Ker.prod_val, Ker.id, Ker.delta_val]
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · simp
  · intro v _ hv; simp [hv]

end

/-- A system of folds and their common target. -/
structure Scene (P : Type) where
  Q : Type
  o : Q
  U : Type
  [fintype : Fintype U]
  [nonempty : Nonempty U]
  fold : U → P → Q

attribute [instance] Scene.fintype Scene.nonempty

variable {P R K : Type} {page : P → R} {s : Scene P}

/-- A plan for a twist. Jobs J each have a label (fold map),
a set B of bundles, and (supplied separately) a bundle length.
Permutations move bundles within a job. -/
structure Plan (page : P → R) (s : Scene P) where
  W : Type
  [fw : Fintype W]
  [nw : Nonempty W]
  J : Type
  [fj : Fintype J]
  label : J → s.U
  B : J → Type
  [fb : ∀ j, Fintype (B j)]
  perm : W → R → (j : J) → Perm (B j)

attribute [instance] Plan.fw Plan.nw Plan.fj Plan.fb

namespace Plan
variable (A : Plan page s)

abbrev g (w : A.W) (j : A.J) (p : P) : Perm (A.B j) :=
  A.perm w (page p) j

abbrev f (j : A.J) : P → s.Q := s.fold (A.label j)

@[instance_reducible] def box (sides : A.J → Box P) : Box s.Q :=
  (Box.leg s.o A.W).prod (Box.pi fun j =>
    Box.pi fun _ : A.B j => (sides j).push (A.f j))

variable [Field K]

@[instance_reducible] def film (t : A.J → Ten P K) : Ten s.Q K :=
  (A.box fun j => (t j).toBox).tensor fun x =>
    ∏ j, ∏ b, (t j).val (play (t j).toBox (A.g x.1 j) (x.2 j) b)

lemma film_val (t : A.J → Ten P K) (x) :
    (A.film t).val x =
      ∏ j, ∏ b, (t j).val (play (t j).toBox (A.g x.1 j) (x.2 j) b) :=
  rfl

lemma film_restrict (l : LogVal K)
    {t u : A.J → Ten P K} (h : ∀ j, l.Restr (t j) (u j)) :
    l.Restr (A.film t) (A.film u) := by
  choose k hk he using h
  let d (j) := Ker.pi fun _ : A.B j => (k j).push (A.f j)
  refine ⟨(Ker.id _ K).prod (Ker.pi d), ?_, funext fun ⟨w,y⟩ => ?_⟩
  · exact (l.allows_id _).prod (Ker.In.pi (G := l.gate) fun j =>
      Ker.In.pi fun _ => hk j)
  rw [act_row, film_val]
  let x (j) (i) := ∏ b, (u j).val (play (u j).toBox (A.g w j) i b)
  refine (act_many d x y).trans (Finset.prod_congr rfl fun j _ => ?_)
  rw [← he]
  exact act_play (A.g w j) (k j) _ (y j)

lemma film_le (F : TF s.Q K) {t u : A.J → Ten P K}
    (h : ∀ j, F.logVal.Restr (t j) (u j)) : F (A.film t) ≤ F (A.film u) :=
  F.restrict (A.film_restrict _ h)

lemma film_iso (F : TF s.Q K) {t u : A.J → Ten P K}
    (e : ∀ j, (t j).Iso (u j)) : F (A.film t) = F (A.film u) :=
  le_antisymm
    (A.film_le F fun j => F.logVal.restrict_iso (e j))
    (A.film_le F fun j => F.logVal.restrict_iso (e j).symm)

lemma film_mul_val (t u : A.J → Ten P K) (x) :
    (A.film fun j => t j*u j).val x =
      (A.film t).val (x.1, fun j b => (x.2 j b).1) *
      (A.film u).val (x.1, fun j b => (x.2 j b).2) := by
  rw [film_val, film_val, film_val, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  exact congrArg (t j*u j).val (play_prod (t j).toBox (u j).toBox _ _ _)

lemma read_le {X : Type} (F : TF X K) {t u : Ten X K}
    (f : t.I → u.I) (hf : t.fmt.Morph u.fmt f)
    (hv : ∀ i, t.val i = u.val (f i)) : F t ≤ F u := by
  exact le_trans (F.apply_mk_congr (b := t.toBox) (funext hv)).le (F.read_le _ f hf)

lemma film_mul_le (F : TF s.Q K) (t u : A.J → Ten P K) :
    F (A.film fun j => t j*u j) ≤ F (A.film t) + F (A.film u) := by
  rw [← F.mul]
  exact read_le F (fun x => ((x.1, fun j b => (x.2 j b).1),
                            (x.1, fun j b => (x.2 j b).2)))
    (fun _ _ _ h =>
      ⟨⟨h.1,fun j b p e => (h.2 j b p e).1⟩,
       ⟨h.1,fun j b p e => (h.2 j b p e).2⟩⟩) (A.film_mul_val t u)

/-- Row when permutations do nothing -/
@[instance_reducible] def plain (t : A.J → Ten P K) : Ten s.Q K :=
  Ten.pi fun j => Ten.pi fun _ : A.B j => (t j).push (A.f j)

lemma film_const {s₀ : Finset P} (r : R) (hs : ∀ p ∈ s₀, page p = r)
    {t : A.J → Ten P K} (ht : ∀ j, (t j).On s₀) (x) :
    (A.film t).val x = (A.plain t).val x.2 := by
  rw [film_val]
  unfold plain
  rw [Ten.pi_val, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Ten.pi_val, finprod_eq_prod_of_fintype]
  refine Fintype.prod_equiv (A.perm x.1 r j) _ _ fun b =>
    congrArg (t j).val (play_single _ _ (ht j) _ ?_ _ _)
  exact fun p hp => by unfold g; rw [hs p hp]

lemma film_plain (F : TF s.Q K) {t : A.J → Ten P K}
    (ht : ∀ x, (A.film t).val x = (A.plain t).val x.2) :
    F (A.film t) = F (A.plain t) :=
  le_antisymm
    (read_le F Prod.snd (fun _ _ _ h => h.2) ht)
    (read_le F (fun y => ((Classical.ofNonempty : A.W), y))
      (fun _ _ _ h => ⟨fun _ => rfl, h⟩) (fun y => (ht (_,y)).symm))

lemma film_mul (F : TF s.Q K) {t : A.J → Ten P K}
    (ht : ∀ x, (A.film t).val x = (A.plain t).val x.2)
    (u : A.J → Ten P K) :
    F (A.film fun j => t j*u j) = F (A.plain t) + F (A.film u) := by
  apply le_antisymm
  · rw [← A.film_plain F ht]
    exact A.film_mul_le F _ _
  rw [← F.mul]
  refine read_le F (fun x => (x.2.1, fun j b => (x.1 j b, x.2.2 j b)))
    (fun _ _ _ h => ⟨h.2.1,fun j b p e => ⟨h.1 j b p e,h.2.2 j b p e⟩⟩) ?_
  intro x
  rw [Ten.mul_val, film_mul_val,ht]
  rfl

/-- Twist by repeating a single tensor. -/
abbrev twist (L : A.J → ℕ) (t : Ten P K) : Ten s.Q K :=
  A.film (fun j => t ^ L j)

/-- Ignore placements: rows are permutations of the same plain tensor. -/
def rotate (t : A.J → Ten P K) (w : A.W) : Perm (A.plain t).I :=
  Equiv.piCongrRight (fun j => playPerm (t j).toBox (A.g w j))

lemma film_rotate (t : A.J → Ten P K) (w : A.W) (x : (A.plain t).I) :
    (A.film t).val (w, x) = (A.plain t).val (A.rotate t w x) := by
  unfold plain
  simp only [film_val, Ten.pi_val, finprod_eq_prod_of_fintype]
  rfl

lemma film_nz {t : A.J → Ten P K} (ht : ∀ j, (t j).NZ) : (A.film t).NZ := by
  have hn : (A.plain t).NZ := by simp [plain, ht]
  obtain ⟨x,hx⟩ := (Ten.nz_iff _).mp hn
  let w : A.W := Classical.ofNonempty
  refine (Ten.nz_iff _).mpr ⟨(w,(A.rotate t w).symm x), ?_⟩
  rwa [film_rotate, apply_symm_apply]

lemma twist_nz (L : A.J → ℕ) {t : Ten P K} (ht : t.NZ) : (A.twist L t).NZ :=
  A.film_nz fun _ => ht.pow _

lemma twist_mul (F : TF s.Q K) (L : A.J → ℕ) (t u : Ten P K) :
    F (A.twist L (t*u)) =
      F (A.film fun j => t^(L j) * u^(L j)) :=
  A.film_iso F (fun _ => .mulPow ..)

lemma twist_mul_le (F : TF s.Q K) (L : A.J → ℕ) (t u : Ten P K) :
    F (A.twist L (t*u)) ≤ F (A.twist L t) + F (A.twist L u) := by
  rw [twist_mul]
  exact A.film_mul_le F (fun j => t ^ (L j)) (fun j => u ^ (L j))

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
