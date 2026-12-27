module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Rate

/-!
# Completing a rate

Sequential catalyst argument from H's branching proof, using Zorn to
work with arbitrary fields and point sets. This completion theorem
also streamlines other uses of subadditive costs (e.g. for p-adic
envelopes and midpoint insertion).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Rate

variable {P K : Type} [Field K] {l : LogVal K} {C : Finset P → ℝ}
  {t u v w : Ten P K} {r : ℝ}
  {R S U : Rate l C}

/-- `S` improves on `R` while retaining the factors already sharp at
`R`. Moreover the improvement is witnessed on finite tests to any
positive tolerance by adjoining one auxiliary tensor, sharp at `S`. -/
structure Step (R S : Rate l C) : Prop where
  cheap : ∀ {t r}, R.cheap t r → S.cheap t r
  sharp : ∀ {t r}, R.Sharp t r → S.Sharp t r
  catalyst : ∀ f : Finset (Ten P K × ℝ), (∀ x ∈ f, S.cheap x.1 x.2) →
    ∀ ε > 0, ∃ a r, S.Sharp a r ∧
      ∀ x ∈ f, R.cheap (a*x.1) (r+x.2+ε)

namespace Step

lemma refl (R : Rate l C) : Step R R where
  cheap := id
  sharp := id
  catalyst f h ε hε := by
    refine ⟨1,0,R.sharp_one,fun x hx =>
      R.one_mul.mpr (R.mono (h x hx) (by linarith))⟩

lemma catalyst_family (hs : Step R S) {ι : Type*} [Finite ι]
    (t : ι → Ten P K) (r : ι → ℝ) (h : ∀ i, S.cheap (t i) (r i))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a b, S.Sharp a b ∧ ∀ i, R.cheap (a*t i) (b+r i+ε) := by
  let f := (Set.finite_range (fun i => (t i,r i))).toFinset
  obtain ⟨a,b,ha,hb⟩ := hs.catalyst f (by
    intro x hx; simp only [f, Set.Finite.mem_toFinset] at hx
    obtain ⟨i,rfl⟩ := hx; exact h i) ε hε
  exact ⟨a,b,ha,fun i => hb (t i,r i)
    ((Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩)⟩

lemma trans (hs : Step R S) (hu : Step S U) : Step R U where
  cheap h := hu.cheap (hs.cheap h)
  sharp h := hu.sharp (hs.sharp h)
  catalyst f h ε hε := by
    obtain ⟨a,b,ha,hb⟩ := hu.catalyst f h _ (half_pos hε)
    obtain ⟨c,d,hc,hd⟩ := hs.catalyst_family
      (fun x : f => a*x.val.1)
      (fun x => b+x.val.2+ε/2) (fun x => hb _ x.property) _ (half_pos hε)
    refine ⟨_,_,(hu.sharp hc).mul ha, ?_⟩
    intro x hx
    exact R.mono (R.assoc.mpr (hd ⟨x,hx⟩)) (by linarith)

end Step

section Upper

variable {s : Set (Rate l C)} (hs : DirectedOn Step s) (hne : s.Nonempty)

def upper {s : Set (Rate l C)} (hs : DirectedOn Step s) (hne : s.Nonempty) :
    Rate l C where
  cheap t r := ∃ R ∈ s, R.cheap t r
  finite t := by
    obtain ⟨R,hR⟩ := hne; obtain ⟨r,h⟩ := R.finite t
    exact ⟨r,R,hR,h⟩
  mono := by
    rintro _ _ _ ⟨R,hR,h⟩ hrs
    exact ⟨R,hR,R.mono h hrs⟩
  scalar x r := by
    constructor
    · rintro ⟨R,-,h⟩; exact (R.scalar ..).mp h
    · intro h
      obtain ⟨R,hR⟩ := hne; exact ⟨R,hR,(R.scalar ..).mpr h⟩
  restrict := by
    rintro _ _ _ ⟨R,hR,h⟩ e
    exact ⟨R,hR,R.restrict h e⟩
  mul := by
    rintro _ _ _ _ ⟨R,hR,h⟩ ⟨S,hS,g⟩
    obtain ⟨U,hU,r,s⟩ := hs _ hR _ hS
    exact ⟨U,hU,U.mul (r.cheap h) (s.cheap g)⟩
  add := by
    rintro _ _ _ _ _ f hb ⟨R,hR,h⟩ ⟨S,hS,g⟩
    obtain ⟨U,hU,r,s⟩ := hs _ hR _ hS
    exact ⟨U,hU,U.add f hb (r.cheap h) (s.cheap g)⟩

lemma upper_root (hr : ∀ R ∈ s, R.Root) : (upper hs hne).Root := by
  rintro _ _ n hn ⟨R,hR,h⟩; exact ⟨R,hR,hr R hR n hn h⟩

lemma upper_sharp (hR : R ∈ s) (h : R.Sharp t r) :
    (upper hs hne).Sharp t r := by
  refine ⟨⟨R,hR,h.1⟩, ?_⟩
  rintro u y ⟨S,hS,g⟩
  obtain ⟨U,hU,hr,hs⟩ := hs _ hR _ hS
  exact ⟨U,hU,(hr.sharp h).2 u y (hs.cheap g)⟩

lemma upper_fin (hR : R ∈ s) (f : Finset (Ten P K × ℝ))
    (h : ∀ x ∈ f, (upper hs hne).cheap x.1 x.2) :
    ∃ S ∈ s, Step R S ∧ ∀ x ∈ f, S.cheap x.1 x.2 := by
  classical
  induction f using Finset.induction_on with
  | empty => exact ⟨R,hR,.refl _,by simp⟩
  | @insert x f _ ih =>
    obtain ⟨S,hS,rs,g⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    obtain ⟨T,hT,hx⟩ := h x (by simp)
    obtain ⟨U,hU,su,tu⟩ := hs _ hS _ hT
    refine ⟨U,hU,rs.trans su, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact tu.cheap hx
    · exact su.cheap (g y hy)

lemma step_upper (hR : R ∈ s) : Step R (upper hs hne) where
  cheap h := ⟨R,hR,h⟩
  sharp h := upper_sharp hs hne hR h
  catalyst f h ε hε := by
    obtain ⟨S,hS,rs,g⟩ := upper_fin hs hne hR f h
    obtain ⟨a,b,ha,hb⟩ := rs.catalyst f g ε hε
    exact ⟨a,b,upper_sharp hs hne hS ha,hb⟩

end Upper

def closure (R : Rate l C) : Rate l C where
  cheap t r := R.price t ≤ (r : WithBot ℝ)
  finite t := (R.finite t).imp fun _ => R.price_le
  mono h hrs := h.trans (WithBot.coe_le_coe.mpr hrs)
  scalar _ _ := by rw [price_scalar]
  restrict h e := (R.price_restrict e).trans h
  mul := by
    intro t u r s ht hu
    rw [R.price_le_iff] at *
    intro ε hε
    exact R.mono (R.mul (ht _ (half_pos hε)) (hu _ (half_pos hε))) (by linarith)
  add := by
    intro t b x y r f hb h g
    rw [R.price_le_iff] at h g ⊢
    intro ε hε
    exact R.mono (R.add f hb (h ε hε) (g ε hε)) (by linarith)

lemma closure_root (hR : R.Root) : R.closure.Root := by
  intro t r n hn h
  apply R.price_le_iff.mpr
  intro ε hε
  apply hR n hn
  rw [mul_add]
  exact R.price_le_iff.mp h _ (by positivity)

lemma step_closure (R : Rate l C) : Step R R.closure where
  cheap := R.price_le
  sharp := by
    intro a r h
    refine ⟨R.price_le h.1, fun t y hy => R.price_le_iff.mpr (fun ε hε =>
      R.mono (h.2 t _ (R.price_le_iff.mp hy ε hε)) (by linarith))⟩
  catalyst f h ε hε := by
    refine ⟨1,0,sharp_one _,fun x hx => R.one_mul.mpr ?_⟩
    rw [zero_add]
    exact R.price_le_iff.mp (h x hx) ε hε

section Stabilize

variable {z : Ten P K} {p : ℝ} (hR : R.Root)
  (h : R.cheap z p) (hp : R.price z = (p : WithBot ℝ))

include h in
lemma pad {m n : ℕ} (hm : R.cheap (z^m*t) (m*p+r)) (hle : m ≤ n) :
    R.cheap (z^n*t) (n*p+r) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm, R.iso ((Ten.Iso.powAdd ..).mul (.refl t)), R.assoc]
  simpa only [Nat.cast_add, add_mul, add_assoc] using R.mul (R.pow h k) hm

lemma cost0 (ht : R.cheap t r) :
    R.cheap (z^(0:ℕ)*t) ((0:ℕ)*p+r) := by
  rw [R.iso ((Ten.Iso.powZero _).mul (.refl t)), R.one_mul]
  simpa

include hR hp in
lemma pow_cost (n : ℕ) (ht : R.cheap (z^n) r) : n*p ≤ r := by
  by_cases hn : 0 < n
  · have hpos : (0:ℝ) < n := by exact_mod_cast hn
    suffices p ≤ r / n by rwa [mul_comm, ← le_div_iff₀ hpos]
    rw [← WithBot.coe_le_coe, ← hp]
    exact R.price_le (hR n hn (by rwa [mul_div_cancel₀ _ hpos.ne']))
  · obtain rfl : n = 0 := by omega
    simpa using R.one_iff.mp ((R.iso (.powZero _)).mp ht)

lemma smul_scalar (x y : K) :
    x • (Ten.scalar y : Ten P K) = Ten.scalar (x*y) := rfl

lemma sharp_scalar {x : K} (hx : l x = (r : WithBot ℝ)) :
    R.Sharp (Ten.scalar x) r := by
  have hx0 : x ≠ 0 := fun he => by simp [he] at hx
  have hinv : l x⁻¹ = ((-r : ℝ) : WithBot ℝ) := by
    have eq := l.map_mul x⁻¹ x
    rw [hx, inv_mul_cancel₀ hx0, l.map_one] at eq
    generalize l.toFun x⁻¹ = a at *
    induction a
    · simp at eq
    · rename_i a
      have : 0 = a + r := WithBot.coe_eq_coe.mp eq
      exact congrArg _ (by linarith)
  refine ⟨(R.scalar ..).mpr hx.le, ?_⟩
  intro t y ht
  have hu := R.assoc.mpr (R.mul ((R.scalar ..).mpr hinv.le) ht)
  rw [R.iso ((Ten.Iso.scalarMul ..).mul (.refl t)),
    smul_scalar, inv_mul_cancel₀ hx0] at hu
  exact R.mono (R.one_mul.mp hu) (by linarith)

def stab {z : Ten P K} {p : ℝ} (hR : R.Root)
    (h : R.cheap z p) (hp : R.price z = (p : WithBot ℝ)) :
    Rate l C where
  cheap t r := ∃ n : ℕ, R.cheap (z^n*t) (n*p+r)
  finite t := by obtain ⟨r,ht⟩ := R.finite t; exact ⟨r,0,cost0 ht⟩
  mono := by
    rintro t r s ⟨n,ht⟩ hrs; exact ⟨n,R.mono ht (by linarith)⟩
  scalar x r := by
    refine ⟨?_,fun hx => ⟨0,cost0 ((R.scalar ..).mpr hx)⟩⟩
    rintro ⟨n,ht⟩
    generalize hx : l.toFun x = a
    induction a
    · exact bot_le
    · have := pow_cost hR hp n ((sharp_scalar hx).2 _ _ (R.commute.mp ht))
      exact WithBot.coe_le_coe.mpr (by linarith)
  restrict := by
    rintro t u r ⟨n,hu⟩ e
    exact ⟨n,R.restrict hu ((LogVal.Restr.refl _ _).mul e)⟩
  mul := by
    rintro t u r s ⟨n,ht⟩ ⟨m,hu⟩
    refine ⟨n+m, ?_⟩
    rw [R.iso ((Ten.Iso.powAdd ..).mul (.refl _)), R.iso (interchange ..)]
    exact R.mono (R.mul ht hu) (by push_cast; linarith)
  add := by
    rintro t b x y r f hb ⟨n,hx⟩ ⟨m,hy⟩
    refine ⟨max n m,R.assoc.mp ?_⟩
    rw [← add_assoc]
    exact R.add f hb
      (R.assoc.mpr (pad h hx (le_max_left ..)))
      (R.assoc.mpr (pad h hy (le_max_right ..)))

lemma stab_root : (stab hR h hp).Root := by
  rintro t r n hn ⟨m,hx⟩
  refine ⟨m,hR n hn ?_⟩
  have hh := pad h hx (show m ≤ m*n by exact Nat.le_mul_of_pos_right _ hn)
  rw [R.iso ((Ten.Iso.powMul ..).mul (.refl _)), ← R.iso (.mulPow ..)] at hh
  exact R.mono hh (by push_cast; exact le_of_eq (by ring))

lemma stab_sharp : (stab hR h hp).Sharp z p := by
  refine ⟨⟨0,cost0 h⟩, ?_⟩
  rintro t r ⟨n,ht⟩
  refine ⟨n+1, ?_⟩
  rw [R.iso ((Ten.Iso.powSucc ..).mul (.refl _)), R.assoc]
  exact R.mono ht (by push_cast; linarith)

lemma step_stab : Step R (stab hR h hp) where
  cheap hx := ⟨0,cost0 hx⟩
  sharp := by
    intro a b ha
    refine ⟨⟨0,cost0 ha.1⟩, ?_⟩
    rintro t r ⟨n,ht⟩
    rw [← R.assoc,R.iso ((Ten.Iso.mulComm ..).mul (.refl _)),R.assoc] at ht
    exact ⟨n,R.mono (ha.2 _ _ ht) (by linarith)⟩
  catalyst f hx ε hε := by
    choose n hn using show ∀ x : f, ∃ n : ℕ, R.cheap (z^n*x.val.1) (n*p+x.val.2)
      from fun x => hx _ x.property
    let m := Finset.univ.sup n
    refine ⟨_,_,(stab_sharp hR h hp).pow m,?_⟩
    intro x hx
    exact R.mono (pad h (hn ⟨x,hx⟩) (show _ ≤ m from Finset.le_sup (Finset.mem_univ _)))
      (by linarith)

end Stabilize

lemma sharpen (hR : R.Root) (hp : R.price t = (r : WithBot ℝ)) :
    ∃ S, Step R S ∧ S.Root ∧ S.Sharp t r := by
  have hc : R.closure.cheap t r := hp.le
  have he : R.closure.price t = (r : WithBot ℝ) := by
    apply le_antisymm (R.closure.price_le hc)
    exact R.closure.le_price fun _ hx => hp.ge.trans hx
  exact ⟨_, R.step_closure.trans (step_stab (closure_root hR) hc he),
    stab_root .., stab_sharp ..⟩

lemma exists_complete (hR : R.Root) :
    ∃ S, Step R S ∧ S.Complete := by
  let : Preorder (Rate l C) :=
    { le := Step, le_refl := Step.refl, le_trans := fun _ _ _ => Step.trans }
  obtain ⟨S, hS, hs, hmax⟩ :=
    zorn_le_nonempty₀ {r : Rate l C | r.Root}
      (fun _ hroot hchain x hx =>
        ⟨_, upper_root hchain.directedOn ⟨x,hx⟩ (fun _ hr => hroot hr),
          fun _ hz => step_upper _ _ hz⟩)
      R hR
  refine ⟨S,hS, ?_⟩
  intro t ht
  obtain ⟨p,hp⟩ := S.exists_price ht
  obtain ⟨U,hu,hroot,hsharp⟩ := sharpen hs hp
  exact ⟨_, Step.sharp (hmax hroot hu) hsharp⟩

lemma exposed (h : Step R S) (hc : S.Complete) : R.Exposed (S.tf hc) where
  logVal := rfl
  le _ := R.le_price fun _ ht => S.price_le (h.cheap ht)
  catalyst s ε hε := by
    classical
    let F := S.tf hc
    have hb (x : Ten P K) : S.cheap x (F.real x) := by
      by_cases hx : x.NZ
      · obtain ⟨r,hr⟩ := hc x hx
        have he := WithBot.coe_eq_coe.mp ((F.coe_real hx).trans hr.price)
        rw [he]
        exact hr.1
      · exact S.forced_zero hx _
    obtain ⟨a,b,ha,hx⟩ := h.catalyst_family (fun x : s => x.val) _
      (fun x => hb _) ε hε
    refine ⟨a,ha.nz,?_⟩
    intro x hm
    by_cases ht : x.NZ
    · change _ ≤ S.price a + F x + _
      rw [ha.price,← F.coe_real ht]
      exact R.price_le (hx ⟨x,hm⟩)
    · rw [R.price_eq_bot_iff.mpr (by simp [ht])]
      exact bot_le

theorem attaining (hR : R.Root) (t : Ten P K) :
    ∃ F : TF P K, R.Exposed F ∧ F t = R.price t := by
  by_cases ht : t.NZ
  · obtain ⟨p,hp⟩ := R.exists_price ht
    obtain ⟨S,h,hs,hsharp⟩ := sharpen hR hp
    obtain ⟨U,g,hc⟩ := exists_complete hs
    exact ⟨_, exposed (h.trans g) hc, (g.sharp hsharp).price.trans hp.symm⟩
  · obtain ⟨S,h,hc⟩ := exists_complete hR
    exact ⟨_,exposed h hc, (S.price_eq_bot_iff.mpr ht).trans
      (R.price_eq_bot_iff.mpr ht).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Rate
