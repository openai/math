module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.Thin

/-!
# Spectators and nice presentations

Tagged means in the fee closure of small after appending some
spectator (a portal). This is stable under operations and enjoys
exact interchange, since further spectators can be added freely.

Nice presentations, used for the actual cloud lattices, are
restrictions of tagged atoms. They still include all small;
the flexibility to lift to atoms will be useful later.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
open H.Row Mat

variable {A B C : Slot} {a b : Gauge} {e : Env}
  {x : Program e A} {y : Program e B} {z : Program e C}

theorem Thin.tagged (h : x.Thin a) : x.Tagged a :=
  ⟨h.pp, 1, inferInstance, _, e.law.portal_base 1,
    h.ten (Small.zero (e.fits_own _)).thin⟩

namespace Tagged

theorem pp (h : x.Tagged a) : x.PP a := h.1

theorem mono (h : x.Tagged a) (k : e.GLe a b) : x.Tagged b := by
  obtain ⟨l, _, _, _, p, t⟩ := h
  exact ⟨l.mono k, _, inferInstance, _, p, t.mono (k.mul (.refl ..))⟩

theorem pull (h : x.Tagged a) {f : Op A B} (hf : f.Inj) : (x.pull f).Tagged a := by
  obtain ⟨l, C, _, _, p, t⟩ := h
  refine ⟨l.pull hf, C, inferInstance, _, p, ?_⟩
  rw [ten_pull_left l.rep (.gen _) hf]
  exact t.pull (hf.kron .one)

theorem push (h : x.Tagged a) {f : Op B A} (hf : f.Surj) : (x.push f).Tagged a := by
  obtain ⟨l, C, _, _, p, t⟩ := h
  refine ⟨l.push hf, C, inferInstance, _, p, ?_⟩
  rw [ten_push_atom l (.gen _) hf]
  exact t.push (hf.kron .one)

/-- Spectator argument may be iterated. -/
theorem cancel (h : x.PP a) [Live C] {G : e.Gen C} (p : e.Portal G)
    (k : (x.ten (e.gen G)).Tagged (a * C.own)) :
    x.Tagged a := by
  obtain ⟨-, D, _, _, q, t⟩ := k
  refine ⟨h, C * D, inferInstance, _, e.law.portal_ten p q, ?_⟩
  rw [Shape.own_mul, ← mul_assoc, ← ten_gen, ← ten_assoc h.rep (.gen _) (.gen _)]
  exact t.push (BasisChange.perm _).surj

private theorem ten_of_thin (h : x.PP a)
    (next : ∀ {B b} {y : Program e B}, y.Thin b → (x.ten y).Tagged (a * b))
    (k : y.Tagged b) :
    (x.ten y).Tagged (a * b) := by
  obtain ⟨l, C, _, G, p, t⟩ := k
  apply cancel (h.ten l) p
  rw [mul_assoc]
  have s := next t
  rw [← ten_assoc h.rep l.rep (.gen _)] at s
  simpa using s.push (BasisChange.perm (Reindex.assoc A B C).symm).surj

theorem ten (h : x.Tagged a) (k : y.Tagged b) :
    (x.ten y).Tagged (a * b) := by
  apply ten_of_thin h.pp _ k
  intro _ c _ t
  rw [mul_comm a c, ← ten_swap t.pp.rep h.pp.rep]
  exact (ten_of_thin t.pp (fun u => (t.ten u).tagged) h).push (BasisChange.perm _).surj

private theorem sum_thin (h : x.Thin a) (k : y.Tagged a) :
    (x.sum y).Tagged a := by
  obtain ⟨l, C, _, G, p, t⟩ := k
  refine ⟨h.pp.sum l, C, inferInstance, _, p, ?_⟩
  rw [ten_sum h.pp.rep l.rep (.gen _)]
  exact ((h.ten (Small.portal (e.fits_own C) p).thin).sum t).push (BasisChange.distr ..).surj

theorem sum (h : x.Tagged a) (k : y.Tagged a) :
    (x.sum y).Tagged a := by
  obtain ⟨l, C, _, G, p, t⟩ := h
  apply cancel (l.sum k.pp) p
  rw [ten_sum l.rep k.pp.rep (.gen _)]
  exact (sum_thin t (k.ten (Small.portal (e.fits_own C) p).thin.tagged)).push
    (BasisChange.distr ..).surj

theorem shift (hx : x.Tagged a) (s) : (x.shift s).Tagged a :=
  hx.push (e.lift ..).surj

theorem extend (hx : x.Tagged a) (hy : y.Tagged a) (f : Op B A) :
    (x.extend f y).Tagged a := by
  rw [extend_eq]; exact (hx.sum hy).push ⟨_, cols_inr ..⟩

theorem cut (hx : x.Tagged a) (hy : y.Tagged a) (f : Op B A) :
    (x.cut f y).Tagged a := by
  rw [cut_eq]; exact (hx.sum hy).pull ⟨_, fst_rows ..⟩

theorem sup (hx : x.Tagged a) {w} (hw : Tagged a w) : (x ⊔ w).Tagged a := by
  simpa using hx.extend hw 1

theorem inf (hx : x.Tagged a) {w} (hw : Tagged a w) : (x ⊓ w).Tagged a := by
  simpa using hx.cut hw 1

end Tagged

theorem v_spectator (h : x.PP a) [Live C] {G : e.Gen C} (p : e.Portal G) :
    (x.ten (e.gen G)).v (a * C.own) = x.v a := by
  have k := e.fits_own C
  rw [defect_zero_iff.mp (defect_atom h (.gen G) k), v_gen G k, e.law.portal_zero k p,
    map_zero, add_zero, Place.weight_own]

theorem defect_spectator (h : x.PP a) (k : y.PP b) [Live C] {G : e.Gen C} (p : e.Portal G) :
    defect a (b * C.own) x (y.ten (e.gen G)) = defect a b x y := by
  rw [defect, defect, ← ten_assoc h.rep k.rep (.gen _), ← mul_assoc,
    v_perm ((h.ten k).ten (.gen _ (e.fits_own C))), v_spectator (h.ten k) p,
    v_spectator k p, k.fits.weight_mul (e.fits_own C), Place.weight_own]

theorem Tagged.defect_zero (h : x.Tagged a) (k : y.Tagged b) :
    defect a b x y = 0 := by
  obtain ⟨hl, _, _, _, p, hx⟩ := h
  obtain ⟨kl, _, _, _, q, ky⟩ := k
  rw [← defect_spectator hl kl q, defect_comm hl ky.pp, ← defect_spectator ky.pp hl p,
    ky.defect_zero hx]

/-! ## Nice -/

theorem Nice.tagged (h : x.Nice a) : x.Tagged a := by
  obtain ⟨_, _, p, rfl⟩ := h; exact p.pull inj_inl

theorem Nice.pp (h : x.Nice a) : x.PP a := h.tagged.pp

theorem Nice.mono (h : x.Nice a) (k : e.GLe a b) : x.Nice b := by
  obtain ⟨_, _, p, rfl⟩ := h
  exact ⟨_, _, p.mono k, rfl⟩

theorem Tagged.nice_pull (h : x.Tagged a) (hx : x.Atom)
    {i : Op A B} (hi : i.Inj) : (x.pull i).Nice a := by
  obtain ⟨_, u, hu⟩ := pull_inl (e:=e) hi
  obtain ⟨G, hg⟩ := hx.push u.surj
  exact ⟨_, G, hg ▸ h.push u.surj, by rw [hu, hg]⟩

theorem Tagged.nice (h : x.Tagged a) (hx : x.Atom) : x.Nice a := by
  simpa using h.nice_pull hx .one

theorem Small.nice (h : x.Small a) : x.Nice a := by
  obtain ⟨_, _, _, _, G, hi, hf, k, p, rfl⟩ := h
  exact ((Small.portal k p).push hf).thin.tagged.nice_pull ((Atom.gen G).push hf) hi

namespace Nice

theorem lift (h : x.Nice a) :
    ∃ (C : Slot) (G : e.Gen (A + C)), (e.gen G).Nice a ∧ x = pull (inl A C ℂ) (e.gen G) := by
  obtain ⟨_, _, p, rfl⟩ := h; exact ⟨_, _, p.nice (.gen _), rfl⟩

theorem zero (h : e.Fits a A) : (0 : Program e A).Nice a := (Small.zero h).nice

theorem pull (h : x.Nice a) {f : Op A B} (hf : f.Inj) : (x.pull f).Nice a := by
  obtain ⟨_, _, p, rfl⟩ := h
  rw [pull_pull]
  exact p.nice_pull (.gen _) (inj_inl.mm hf)

theorem push (h : x.Nice a) {f : Op B A} (hf : f.Surj) : (x.push f).Nice a := by
  obtain ⟨_, _, p, rfl⟩ := h
  rw [cross_inl]
  exact (p.push (hf.bidi .one)).nice_pull ((Atom.gen _).push (hf.bidi .one)) inj_inl

theorem sum (h : x.Nice a) (k : y.Nice a) : (x.sum y).Nice a := by
  obtain ⟨_, _, p, rfl⟩ := h
  obtain ⟨_, _, q, rfl⟩ := k
  rw [← pull_bidi]
  exact (p.sum q).nice_pull ((Atom.gen _).sum (.gen _)) (inj_inl.bidi inj_inl)

theorem shift (hx : x.Nice a) (s) : (x.shift s).Nice a :=
  hx.push (e.lift ..).surj

theorem extend (hx : x.Nice a) (hy : y.Nice a) (f : Op B A) :
    (x.extend f y).Nice a := by
  rw [extend_eq]; exact (hx.sum hy).push ⟨_, cols_inr ..⟩

theorem cut (hx : x.Nice a) (hy : y.Nice a) (f : Op B A) :
    (x.cut f y).Nice a := by
  rw [cut_eq]; exact (hx.sum hy).pull ⟨_, fst_rows ..⟩

theorem sup (hx : x.Nice a) {w} (hw : Nice a w) : (x ⊔ w).Nice a := by
  simpa using hx.extend hw 1

theorem inf (hx : x.Nice a) {w} (hw : Nice a w) : (x ⊓ w).Nice a := by
  simpa using hx.cut hw 1

theorem ten (h : x.Nice a) (k : y.Nice b) : (x.ten y).Nice (a * b) := by
  obtain ⟨_, _, p, rfl⟩ := h
  obtain ⟨_, _, q, rfl⟩ := k
  rw [ten_pull (.gen _) (.gen _) inj_inl inj_inl]
  exact (p.ten q).nice_pull ((Atom.gen _).ten (.gen _)) (inj_inl.kron inj_inl)

theorem defect_zero (h : x.Nice a) (k : y.Nice b) : defect a b x y = 0 :=
  h.tagged.defect_zero k.tagged

theorem v_ten (h : x.Nice a) (k : y.Nice b) :
    (x.ten y).v (a * b) = e.weight b B (x.v a) + e.weight a A (y.v b) :=
  defect_zero_iff.mp (h.defect_zero k)

theorem fee_ten (h : x.Nice a) {w} (l : Nice a w) (k : y.Nice b) :
    fee (a * b) (x.ten y) (w.ten y) = e.weight b B (fee a x w) :=
  fee_ten_of_defect h.pp l.pp k.pp (h.defect_zero k) ((h.inf l).defect_zero k)

theorem fee_ten_right (h : x.Nice a) (k : y.Nice b) {w} (l : Nice b w) :
    fee (a * b) (x.ten y) (x.ten w) = e.weight a A (fee b y w) := by
  rw [fee_ten_swap h.pp k.pp h.pp l.pp, k.fee_ten l h]

theorem ten_push_left (h : x.Nice a) (k : y.Nice b) {f : Op C A} (hf : f.Surj) :
    Same (a * b) ((x.push f).ten y) ((x.ten y).push (f ⍟ (1 : Op B B))) := by
  obtain ⟨_, _, s⟩ := hf.splits
  exact same_ten_push h.pp k.pp s ((h.pull s.inj).defect_zero k) ((h.push hf).defect_zero k)

theorem ten_push_right (h : x.Nice a) (k : y.Nice b) {f : Op C B} (hf : f.Surj) :
    Same (a * b) (x.ten (y.push f)) ((x.ten y).push ((1 : Op A A) ⍟ f)) := by
  rw [mul_comm a b, ← ten_swap (k.push hf).pp.rep h.pp.rep, ← ten_swap k.pp.rep h.pp.rep,
    push_push, ← Reindex.swap_nat, ← push_push]
  exact (k.ten_push_left h hf).push (BasisChange.perm _).surj

theorem ten_push (h : x.Nice a) (k : y.Nice b) {D : Slot}
    {f : Op C A} {g : Op D B} (hf : f.Surj) (hg : g.Surj) :
    Same (a * b) ((x.push f).ten (y.push g)) ((x.ten y).push (f ⍟ g)) := by
  apply (h.ten_push_left (k.push hg) hf).trans
  simpa [kron_mm] using (h.ten_push_right k hg).push (hf.kron .one)

theorem ten_extend (h : x.Nice a) (k : y.Nice a) (l : z.Nice b) (f : Op B A) :
    Same (a * b) ((x.extend f y).ten z)
      ((x.ten z).extend (f ⍟ (1 : Op C C)) (y.ten z)) := by
  have s := (h.sum k).ten_push_left l (f:=cols f 1) ⟨_, cols_inr ..⟩
  rwa [← extend_eq, ten_sum h.pp.rep k.pp.rep l.pp.rep,
    push_push, BasisChange.distr_cols, kron_one, ← extend_eq] at s

theorem ten_sup (h : x.Nice a) {w} (l : Nice a w) (k : y.Nice b) :
    Same (a * b) ((x ⊔ w).ten y) (x.ten y ⊔ w.ten y) := by
  simpa using h.ten_extend l k 1

end Nice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
