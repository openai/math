module

public import OAI.NumberTheory.Langlands.CFT.World.System.Bound
public import OAI.NumberTheory.Langlands.CFT.World.Tower
public import OAI.NumberTheory.Langlands.CFT.InvariantGen

/-!
# Building an invariant from seeds

We avoid constructing absolute Galois cohomology and direct limits here:
our seed axioms mark certain classes at finite level with a desired invariant.
Seeds are required to exist at suitable high levels and to propagate by
inflation. The seed method applies uniformly locally and globally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.World.System

open Function

variable {W : World} {K L M : W.Obj}

variable (A : System W)

/-- Type of a seed relation; `R f y x` marks class `y` with invariant `x`.
Only used when `f` is Galois. -/
abbrev SeedRel :=
  ∀ ⦃K L : W.Obj⦄ (f : Emb K L), A.H f → Multiplicative QZ → Prop

/-- Axioms on seeds. We need only weak compatibility with base change:
for any *one* base change `i` and any Galois degree `n`, we can choose
a seed of desired invariant `1/n` (at some level) which restricts
compatibly above `i`. -/
structure Seeds (R : A.SeedRel) : Prop where
  zpow {K L : W.Obj} {f : Emb K L} (hf : f.IsGalois) {y : _} {x : _} :
    R f y x → ∀ l : ℤ, R f (y ^ l) (x ^ l)
  order {K L : W.Obj} {f : Emb K L} (hf : f.IsGalois) {y : _} {x : _} :
    R f y x → orderOf y = orderOf x
  unique {K L : W.Obj} {f : Emb K L} (hf : f.IsGalois) {y : _} {y' : _} {x : _} :
    R f y x → R f y' x → y = y'
  infl {K L M : W.Obj} {f : Emb K L} (hf : f.IsGalois) {y : _} {x : _} (hy : R f y x)
    {u : Emb K M} (hu : u.IsGalois) (j : Emb L M) (e : j.comp f = u) :
    R u (A.infl hf u j e y) x
  abundant {K L K' : W.Obj} {f : Emb K L} (hf : f.IsGalois) (i : Emb K K') :
    ∃ (M : W.Obj) (u : Emb K M) (hu : u.IsGalois) (y : A.H u),
      R u y (mfrac f.degree) ∧
      ∀ {N : W.Obj} (g : Emb K' N) (_hg : g.IsGalois) (j : Emb M N)
        (sq : j.comp u = g.comp i),
        R g (A.res hu g i j sq y) (mfrac f.degree ^ i.degree)

/-- Invariant maps as produced by the seed construction. We include
an after-inflation comparison criterion. -/
structure WithSeeds (R : A.SeedRel) where
  I {K L : W.Obj} (f : Emb K L) : A.H f →* Multiplicative QZ
  invariant {K L : W.Obj} {f : Emb K L} (hf : f.IsGalois) :
    IsInvariant f.degree (I f)
  test {K L M : W.Obj} {f : Emb K L} (hf : f.IsGalois)
    {u : Emb K M} (hu : u.IsGalois) (j : Emb L M) (e : j.comp f = u)
    {y : _} {x : _} (hy : R u y x) (c : A.H f) :
    I f c = x ↔ A.infl hf u j e c = y

variable {A} {R : A.SeedRel}

namespace Seeds

variable (s : A.Seeds R)
include s

theorem abundant_over {f : Emb K L} (hf : f.IsGalois)
    {K' L' : W.Obj} (i : Emb K K') (g : Emb K' L') :
    ∃ (N : W.Obj) (v : Emb K N) (hv : v.IsGalois) (t : Emb L' N)
      (e : (t.comp g).comp i = v)
      (z : A.H v),
      R v z (mfrac f.degree) ∧
      R (t.comp g) (A.res hv (t.comp g) i (.id _) e.symm z) (mfrac f.degree ^ i.degree) := by
  obtain ⟨M, u, hu, y, hy, h⟩ := s.abundant hf i
  obtain ⟨N, v, k, t, hv, ek, et⟩ := common u (g.comp i)
  rw [← Emb.comp_assoc] at et
  refine ⟨N, v, hv, t, et, _, s.infl hu hy hv k ek, ?_⟩
  rw [System.infl, A.res_res _ _ _ _ _ hv]
  exact h _ (Emb.tower hv _ _ et) k _

private theorem witness (hb : A.Bound) {f : Emb K L} (hf : f.IsGalois) :
    ∃ (I : A.H f →* Multiplicative QZ), IsInvariant f.degree I ∧
    ∃ (M : W.Obj) (u : Emb K M) (_ : u.IsGalois) (j : Emb L M) (e : j.comp f = u),
      R u (A.infl hf u j e (invGen f.degree I)) (mfrac f.degree) := by
  obtain ⟨M, u, hu, j, e, y, hy, h⟩ := s.abundant_over hf f (.id _)
  have hj := Emb.tower hu f j e
  rw [pow_mfrac] at h
  have ho := s.order hj h
  rw [orderOf_one, orderOf_eq_one_iff] at ho
  obtain ⟨a, rfl⟩ := A.mem_infl j e hf hu (hb j hj) y ho
  have ord := s.order hu hy
  rw [order_mfrac f.degree_pos.ne',
    orderOf_injective _ (A.infl_injective j e hf hu (hb j hj))] at ord
  have hc := (hb f hf).dvd
  rw [f.card hf] at hc
  obtain ⟨I, hI, rfl⟩ := exists_invariant_gen f.degree_pos.ne' hc a ord
  exact ⟨I, hI, M, u, hu, j, e, hy⟩

private theorem same (hb : A.Bound) {f : Emb K L} (hf : f.IsGalois)
    {I : A.H f →* Multiplicative QZ} (hi : IsInvariant f.degree I)
    {u : Emb K M} (hu : u.IsGalois) (j : Emb L M) (e : j.comp f = u)
    (hw : R u (A.infl hf u j e (invGen f.degree I)) (mfrac f.degree))
    {y x} (hy : R u y x) (c : A.H f) :
    I c = x ↔ A.infl hf u j e c = y := by
  have fw (a : A.H f) (ha : I a = x) : A.infl hf u j e a = y := by
    obtain ⟨k, rfl⟩ := hi.mem_zpowers f.degree_pos.ne' a
    rw [map_zpow, hi.invGen_spec] at ha
    rw [map_zpow]
    exact s.unique hu (s.zpow hu hw k) (ha.symm ▸ hy)
  refine ⟨fw c, ?_⟩
  rintro rfl
  have hx : x ^ f.degree = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← s.order hu hy, orderOf_dvd_iff_pow_eq_one,
      ← map_pow, hi.pow_eq_one, map_one]
  obtain ⟨a, ha⟩ := (hi.mem_range _).mpr hx
  have he := A.infl_injective j e hf hu (hb j (Emb.tower hu f j e)) (fw a ha)
  simpa only [he] using ha

omit s

private theorem infl_trans {f : Emb K L} (hf : f.IsGalois)
    {u : Emb K M} (hu : u.IsGalois) (j : Emb L M) (e : j.comp f = u)
    {N : W.Obj} (v : Emb K N) (k : Emb M N) (ek : k.comp u = v)
    (t : Emb L N) (ht : t.comp f = v) (he : k.comp j = t) (x : A.H f) :
    A.infl hu v k ek (A.infl hf u j e x) = A.infl hf v t ht x := by
  subst t
  rw [System.infl, System.infl, A.res_res _ _ _ _ _ hu]
  rfl

private theorem amalgam {N : W.Obj} (f : Emb K L)
    (j : Emb L M) (k : Emb L N) :
    ∃ (P : W.Obj) (w : Emb K P) (_ : w.IsGalois) (t : Emb L P)
      (a : Emb M P) (b : Emb N P),
      a.comp j = t ∧ b.comp k = t ∧ t.comp f = w := by
  obtain ⟨D, d, a, b, _, ea, eb⟩ := common j k
  obtain ⟨P, w, c, _, hw, ec, _⟩ := common (d.comp f) f
  exact ⟨P, w, hw, c.comp d, c.comp a, c.comp b,
    by rw [Emb.comp_assoc, ea], by rw [Emb.comp_assoc, eb], ec⟩

include s

/-- Existence of invariant maps satisfying seed comparison. -/
theorem exists_withSeeds (hb : A.Bound) : Nonempty (A.WithSeeds R) := by
  classical
  choose I hI hw using fun {K L} (f : Emb K L) hf => s.witness hb (f := f) hf
  let J {K L} (f : Emb K L) := if hf : f.IsGalois then I f hf else 1
  refine ⟨⟨J, fun f => ?_, ?_⟩⟩
  · simp only [J, dite_eq_left f]
    exact hI _ f
  · intro K L N f hf v hv k ek y x hy z
    rw [show J f = I f hf from dite_eq_left hf]
    obtain ⟨M, u, hu, j, ej, h⟩ := hw f hf
    obtain ⟨P, w, hg, t, a, b, ea, eb, et⟩ := amalgam f j k
    have ha : a.comp u = w := by rw [← ej, ← Emb.comp_assoc, ea, et]
    have hb' : b.comp v = w := by rw [← ek, ← Emb.comp_assoc, eb, et]
    have h₁ := s.infl hu h hg a ha
    rw [infl_trans _ _ _ _ _ _ _ t et ea] at h₁
    have h₂ := s.infl hv hy hg b hb'
    rw [s.same hb hf (hI _ hf) hg t et h₁ h₂,
      ← infl_trans (A := A) hf hv k ek w b hb' t et eb,
      (A.infl_injective b hb' hv hg (hb _ (Emb.tower hg v b hb'))).eq_iff]

end Seeds

namespace WithSeeds

variable (D : A.WithSeeds R)

/-- Invariant on seeds. -/
theorem of_seed {f : Emb K L} (hf : f.IsGalois)
    {y x} (hy : R f y x) : D.I f y = x :=
  (D.test hf hf (.id _) rfl hy y).mpr (A.res_id hf y)

/-- Restriction compatibility is automatic. -/
theorem res (s : A.Seeds R)
    {f : Emb K L} (hf : f.IsGalois)
    {K' L' : W.Obj} {g : Emb K' L'} (hg : g.IsGalois)
    (i : Emb K K') (j : Emb L L') (sq : j.comp f = g.comp i) (x : A.H f) :
    D.I g (A.res hf g i j sq x) = D.I f x ^ i.degree := by
  obtain ⟨l, rfl⟩ := (D.invariant hf).mem_zpowers f.degree_pos.ne' x
  rw [map_zpow, map_zpow, map_zpow, ← zpow_natCast _ i.degree, ← zpow_mul,
    mul_comm, zpow_mul, zpow_natCast, (D.invariant hf).invGen_spec]
  congr 1
  obtain ⟨N, v, hv, t, e, z, hz, h⟩ := s.abundant_over hf i g
  have et : (t.comp j).comp f = v := by rw [Emb.comp_assoc, sq]; exact e
  have hi := (D.test hf hv (t.comp j) et hz _).mp (D.invariant hf).invGen_spec
  apply (D.test hg (Emb.tower hv i _ e) t rfl h _).mpr
  rw [← hi, System.infl, System.infl, A.res_res _ _ _ _ _ hg, A.res_res _ _ _ _ _ hv]
  rfl

end WithSeeds

end OAI.NumberTheory.Langlands.CFT.World.System
