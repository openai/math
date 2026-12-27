module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.TenAtom


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
open H.Row Mat

variable {A B C D : Slot} {a b : Gauge} {e : Env}
  {x : Program e A} {y : Program e B}

namespace Small

theorem portal {G : e.Gen A} (h : e.Fits a A) (p : e.Portal G) : (e.gen G).Small a :=
  ⟨_, _, _, _, G, .one, .one, h, p, by simp⟩

theorem zero (h : e.Fits a A) : (0 : Program e A).Small a :=
  portal h (e.law.portal_base A)

theorem pp (hx : x.Small a) : x.PP a := by
  obtain ⟨_, _, _, _, _, hi, hq, h, -, rfl⟩ := hx
  exact ((PP.gen _ h).push hq).pull hi

theorem mono (hx : x.Small a) (hab : e.GLe a b) : x.Small b := by
  obtain ⟨_, _, _, _, _, hi, hq, h, p, rfl⟩ := hx
  exact ⟨_, _, _, _, _, hi, hq, h.mono hab, p, rfl⟩

theorem pull (hx : x.Small a) {f : Op A B} (hf : f.Inj) : (x.pull f).Small a := by
  obtain ⟨_, _, _, _, _, hi, hq, h, p, rfl⟩ := hx
  exact ⟨_, _, _, _, _, hi.mm hf, hq, h, p, pull_pull ..⟩

theorem push (hx : x.Small a) {f : Op B A} (hf : f.Surj) : (x.push f).Small a := by
  obtain ⟨_, _, _, _, G, hi, hq, h, p, rfl⟩ := hx
  obtain ⟨_, u, hu⟩ := pull_inl (e:=e) hi
  rw [hu, push_push, cross_inl, push_push]
  exact ⟨_, _, _, _, G, inj_inl, (hf.bidi .one).mm (u.surj.mm hq), h, p, rfl⟩

theorem sum (hx : x.Small a) (hy : y.Small a) : (x.sum y).Small a := by
  obtain ⟨_, _, _, _, _, hi, hf, h, p, rfl⟩ := hx
  obtain ⟨_, _, _, _, _, hj, hg, k, q, rfl⟩ := hy
  rw [← pull_bidi, ← push_bidi, e.sum_gen]
  exact ⟨_, _, _, _, _, hi.bidi hj, hf.bidi hg, h.add k, e.law.portal_plus p q, rfl⟩

theorem shift (hx : x.Small a) (s) : (x.shift s).Small a :=
  hx.push (e.lift ..).surj

theorem extend (hx : x.Small a) (hy : y.Small a) (f : Op B A) :
    (x.extend f y).Small a := by
  rw [extend_eq]; exact (hx.sum hy).push ⟨_, cols_inr ..⟩

theorem cut (hx : x.Small a) (hy : y.Small a) (f : Op B A) :
    (x.cut f y).Small a := by
  rw [cut_eq]; exact (hx.sum hy).pull ⟨_, fst_rows ..⟩

theorem sup (hx : x.Small a) {w} (hw : Small a w) : (x ⊔ w).Small a := by
  simpa using hx.extend hw 1

theorem inf (hx : x.Small a) {w} (hw : Small a w) : (x ⊓ w).Small a := by
  simpa using hx.cut hw 1

theorem ten (hx : x.Small a) (hy : y.Small b) : (x.ten y).Small (a * b) := by
  obtain ⟨_, _, _, _, G, hi, hf, h, p, rfl⟩ := hx
  obtain ⟨_, _, _, _, H, hj, hg, k, q, rfl⟩ := hy
  refine ⟨_, _, _, _, _, hi.kron hj, hf.kron hg, h.mul k, e.law.portal_ten p q, ?_⟩
  rw [e.push_gen _ hf, e.push_gen _ hg, ten_pull_gen _ _ hi hj, G.ten_push H,
    e.push_gen _ (hf.kron hg)]

end Small

theorem coValue_ten (G : e.Gen A) (H : e.Gen B)
    (h : e.Fits a A) (k : e.Fits b B) :
    e.coValue (a * b) (G.ten H) =
      e.weight b B (e.coValue a G) + e.weight a A (e.coValue b H) := by
  simp only [RowData.coValue, e.law.opp_ten, map_add, h.weight_tally, k.weight_tally,
    mul_comm b a]

/-- Portal restriction is paid for by projecting in the opposite cloud. -/
theorem portal_restrict {G : e.Gen A} (p : e.Portal G) (h : e.Fits a A)
    {i : Op A C} (hi : i.adj ◆ i = 1) :
    ((e.gen G).pull i).v a =
      -e.coValue a (G.push (RowData.surj_transpose ⟨_, hi⟩)) := by
  obtain ⟨D, _, s⟩ := OPair.exists_isometry hi
  rw [v_present_orth G h s, e.law.portal_zero h p, zero_sub]
  congr 1
  have t := e.law.complement s.frame s.unitary h p
  simpa using t

private theorem portal_product {G : e.Gen A} (p : e.Portal G) (h : e.Fits a A)
    {H : e.Gen B} (q : e.Portal H) (k : e.Fits b B)
    {i : Op A C} {j : Op B D} (hi : i.adj ◆ i = 1) (hj : j.adj ◆ j = 1) :
    defect a b ((e.gen G).pull i) ((e.gen H).pull j) = 0 := by
  have u : i.Inj := ⟨_, hi⟩
  have v : j.Inj := ⟨_, hj⟩
  rw [defect_zero_iff, ten_pull_gen _ _ u v,
    portal_restrict p h hi, portal_restrict q k hj,
    portal_restrict (e.law.portal_ten p q) (h.mul k) (by simp [kron_mm, hi, hj])]
  rw [map_neg, map_neg, ← neg_add, ← coValue_ten _ _ (h.inj u) (k.inj v), G.ten_push H]

/-- To show zero defect on small against a fixed y,
suffices to treat isometric portal restrictions. -/
private theorem defect_reduce (hx : x.Small a) (hy : y.PP b)
    (hr : ∀ {A C} {G : e.Gen A} (_ : e.Portal G) (_ : e.Fits a A)
      {i : Op A C} (_ : i.adj ◆ i = 1), defect a b ((e.gen G).pull i) y = 0) :
    defect a b x y = 0 := by
  apply le_antisymm _ (defect_nonneg hx.pp hy)
  obtain ⟨_, _, _, f, G, hi, hf, h, p, rfl⟩ := hx
  obtain ⟨_, g, s⟩ := hi.splits
  -- composed projection g ◆ f
  obtain ⟨_, j, r⟩ := (s.surj.mm hf).splits
  have d : defect a b ((e.gen G).pull j) y = 0 := by
    obtain ⟨u, _, k, he⟩ := r.inj.iso
    rw [← he, ← pull_pull, pull_change]
    exact (defect_change ((PP.gen _ h).pull ⟨_, k⟩) hy u.symm).trans (hr p h k)
  -- compare laxity gaps for g only vs composed
  rw [← d, defect_pull_atom (.gen G) h hy r,
    defect_pull_atom ((Atom.gen G).push hf) (h.surj hf) hy s, push_push]
  apply sub_le_sub_left
  have hG := PP.gen G h
  refine v_mono ((hG.ten hy).push (r.surj.kron .one))
    (((hG.push hf).ten hy).push (s.surj.kron .one)) ?_
  simpa [kron_mm] using push_mono (g ⍟ (1 : Op B B)) (ten_push_le hG hy.rep hf)

theorem Small.defect_zero (hx : x.Small a) (hy : y.Small b) :
    defect a b x y = 0 := by
  apply defect_reduce hx hy.pp
  intro _ _ G p h i hi
  have z := (PP.gen G h).pull ⟨_, hi⟩
  rw [defect_comm z hy.pp]
  exact defect_reduce hy z (fun q k _ hj => portal_product q k p h hj hi)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
