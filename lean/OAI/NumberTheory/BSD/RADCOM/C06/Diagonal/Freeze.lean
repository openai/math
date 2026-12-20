module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Cheap
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Thin
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic

/-!
# Freezing the diagonal

Freeze successively along all difference rays, thickness ε. Output
the frozen systems D and wall homs q from the original W.
In particular:

* q monic at left-thin widths;
* controlled length formula on D: determinant on collapsed coordinates;
* D kills the freeze walls; q has a lifting property, also after
  applying an exact functor;
* marker descent;
* cheap walls act monically.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open Sheet WallDom
local notation "R" => WallDom.rat

variable {g : Chart} {p s : Finset ℕ} {i j : ℕ} {A : HMat ℕ} {C : Sheet}

namespace Chart

/-- Wall to freeze (at stage i) along the j-th difference. -/
def wall (g : Chart) (i j : ℕ) : Wall ℤ := ⟨g.delta j, 0, eps i⟩

abbrev dom (g : Chart) (p : Finset ℕ) := R (g.l ∪ p)

theorem closed (g : Chart) (p) : (g.dom p).Closed := rat_closed _

theorem leftClosed (g : Chart) (p) : (g.dom p).MarkClosed (R g.l).Valid :=
  markClosed_rat _ Finset.subset_union_left

theorem Scope.step (hp : g.Scope p) (i) (hj : j ∈ g.l) :
    (g.dom p).Step (g.wall i j) :=
  ⟨(g.delta_ray hj).mono (Finset.union_subset_union_right hp.lower), eps_rat i, (eps_pos i).le⟩

/-- Left-thin widths at a fixed width on p. -/
def strip (g : Chart) (A : HMat ℕ) : Widths := fun i => thin g.l i + A

theorem strip_valid (g : Chart) (ha : (R p).Valid A) (i) :
    (g.dom p).Valid (g.strip A i) :=
  ((thin_valid ..).mono Finset.subset_union_left).add (ha.mono Finset.subset_union_right)

end Chart

variable [C.Length]

/-- Specifications after freezing along the subset s of left axes. -/
structure Frozen (g : Chart) (p : Finset ℕ) (i : ℕ) (s : Finset ℕ) (b : HMat ℕ) (c : ℝ)
    (W D : WallRep C ℤ) (q : HMat ℕ → C.Arr) : Prop where
  laws : D.Laws (g.dom p)
  cover : D.Cover (g.dom p)
  hom : W.Hom (g.dom p) D q
  rank {A : _} : (g.dom p).Valid A →
    (D.X A).rk = scale (g.l \ s) i * c *
      ((b + A.pull g.J).restr ((g.l \ s) ∪ p)).detP
  mono {A : _} : (R p).Valid A → (q (g.strip A i)).Mono
  kills {j : _} : j ∈ s → D.Kills (g.dom p) (g.wall i j)
  mark {T : Tower} [T.BasicLaws] [C.Linear KB] {m : MarkMap T C} :
    Acts (g.l ∪ p) g.l W m →
    ∃ n, Acts (g.l ∪ p) g.l D n ∧ m.Intertwine (g.dom p) (R g.l).Valid n q

  lift {C' : Sheet} (F : C.Map C') [F.Total] [F.PP]
      {V : WallRep C' ℤ} {f : HMat ℕ → C'.Arr} :
    V.Laws (g.dom p) → (∀ j ∈ g.l, V.Kills (g.dom p) (g.wall i j)) →
    (W.map F).Hom (g.dom p) V f →
    ∃ a, (D.map F).Hom (g.dom p) V a ∧
      ∀ ⦃A⦄, (g.dom p).Valid A → a A ⊚ F.arr (q A) = f A

namespace Frozen

variable {b : HMat ℕ} {c : ℝ} {W D : WallRep C ℤ} {q : HMat ℕ → C.Arr}
  (h : Frozen g p i s b c W D q) (hp : g.Scope p)

include hp in
theorem empty (hb : (R p).Valid b) (std : Shifted W (g.l ∪ p) (scale g.l i * c) b) :
    Frozen g p i ∅ b c W W (fun A => (W.X A).id) where
  laws := std.laws
  cover := std.cover
  hom := .id std.laws.typed
  rank ha := by
    rw [std.rk ha, Finset.sdiff_empty, ← g.det_pull_J hp
      (((hb.mono Finset.subset_union_right).add ha).on), HMat.add_pull,
      g.pull_J ((hb.mono hp.upper).on)]
  mono _ := by simp
  kills hj := by simp at hj
  mark hm := ⟨_, hm, MarkMap.Intertwine.id hm.laws.typed⟩
  lift := by
    intro _ F _ _ _ f _ _ hf
    refine ⟨_, hf, fun A ha => ?_⟩
    rw [F.arr_idT]
    exact Arr.comp_id (hf.on ha).src

include h hp

private theorem profile (hj : j ∈ g.l \ s) (ha : (g.dom p).Valid A) :
    ∃ a, D.Profile (g.dom p) (Length.loc C) A (g.wall i j).v a
      (scale (g.l \ s) i * c *
        ((b + A.pull g.J).restr ((g.l \ insert j s) ∪ p)).detP) := by
  have hm := (Finset.mem_sdiff.mp hj).1
  have hn := Finset.disjoint_left.mp hp.disj hm
  obtain ⟨a,e⟩ := coord_profile (Finset.mem_union_left p hj) (b + A.pull g.J)
  have erase : ((g.l \ s) ∪ p).erase j = (g.l \ insert j s) ∪ p := by
    ext x
    by_cases hx : x = j <;> simp [hx, hn]
  refine ⟨a, fun t ht => ?_⟩
  change (D.X _).rk = _
  rw [h.rank ((g.closed p).step' ha (hp.step i hm).ray ht)]
  dsimp only [Chart.wall]
  rw [HMat.add_pull, HMat.smul_pull, ← QMat.sq_mul, g.delta_J hm, ← add_assoc, e,
    erase, ← mul_assoc]

variable [C.Ranked] [C.Coker] [WallFreezeTheory]

private theorem insertOne (hb : (R p).Valid b) (hs : s ⊆ g.l) (hj : j ∈ g.l \ s) :
    ∃ D' q', Frozen g p i (insert j s) b c W D' q' := by
  have dc := g.closed p
  have hm := (Finset.mem_sdiff.mp hj).1
  have step := hp.step i hm
  have loc := D.isLocal (g.dom p)
  have growth : D.Grows (g.dom p) (Length.loc C) (g.wall i j).v := by
    intro A ha
    obtain ⟨_,pr⟩ := h.profile hp hj ha
    exact pr.growsAt dc loc ha step.ray
  obtain ⟨D', w, fz, l⟩ := growth.exists_freeze dc loc h.laws h.cover step
  refine ⟨D', _, l, fz.cover dc step h.laws l h.cover, h.hom.trans fz.toHom, ?_, ?_, ?_, ?_, ?_⟩
  · intro A ha
    obtain ⟨_,pr⟩ := h.profile hp hj ha
    refine (fz.len dc step loc h.laws h.cover l.typed ha pr).trans ?_
    have card : (g.l \ s).card = (g.l \ insert j s).card + 1 := by
      have e : (g.l \ insert j s) = (g.l \ s).erase j := by
        ext k; by_cases hk : k = j <;> simp [hk]
      rw [e, Finset.card_erase_add_one hj]
    dsimp only [scale, Chart.wall]
    have := eps_pos i
    rw [card, pow_succ]
    field_simp

  · intro A ha
    have hv := g.strip_valid ha i
    refine (fz.mono_of_bot dc step h.laws.typed hv ?_).comp (h.mono ha)
      ((h.hom.on hv).tgt.trans (fz.on hv).src.symm)
    rw [← Ob.rk_eq_zero, h.rank (hv.back step)]
    dsimp only [Chart.wall, Chart.strip, Wall.wt]
    rw [g.thin_back hm (Finset.mem_union_left _ hj) i
      ((ha.mono hp.upper).on) ((hb.mono hp.upper).on), mul_zero]
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact fz.kills
    · exact fz.keeps dc step h.laws l (hp.step i (hs hk)) (h.kills hk)
  · intro T _ _ m act
    obtain ⟨n, act', e⟩ := h.mark act
    obtain ⟨n', ml, e', cv, lin⟩ := fz.mark dc step h.laws l (g.leftClosed p) act'.laws
    exact ⟨n', ⟨ml, lin act'.linear, cv act'.cover⟩, e.trans e'⟩
  · intro C' F _ _ V z lv kills hom
    obtain ⟨a, ah, ea⟩ := h.lift F lv kills hom
    obtain ⟨a', ah', ea'⟩ := (fz.map F dc h.laws.typed l.typed).lift dc step
      (h.laws.map F dc) (l.map F dc) lv (kills j hm) ah
    refine ⟨_, ah', fun A ha => ?_⟩
    rw [F.arr_compT ((h.hom.on ha).tgt.trans (fz.on ha).src.symm),
      ← Arr.comp_assoc, ea' ha, ea ha]

omit h in
theorem exists_frozen (hb : (R p).Valid b)
    (std : Shifted W (g.l ∪ p) (scale g.l i * c) b) (hs : s ⊆ g.l) :
    ∃ D q, Frozen g p i s b c W D q := by
  induction s using Finset.induction with
  | empty => exact ⟨_, _, empty hp hb std⟩
  | insert j s hj ih =>
    obtain ⟨hj',hs'⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨_,_,h⟩ := ih hs'
    exact h.insertOne hp hb hs' (Finset.mem_sdiff.mpr ⟨hj',hj⟩)

end Frozen

/-- A sequence of systems to transfer, equipped with the chosen
frozen diagonal. -/
structure Batch (g : Chart) (p : Finset ℕ) (W : ℕ → WallRep C ℤ) where
  scope : g.Scope p
  b : HMat ℕ
  valid : (R p).Valid b
  c : ℝ
  std (i : ℕ) : Shifted (W i) (g.l ∪ p) (scale g.l i * c) b
  D : ℕ → WallRep C ℤ
  q : ℕ → HMat ℕ → C.Arr
  frozen (i : ℕ) : Frozen g p i g.l b c (W i) (D i) (q i)

namespace Batch
variable {W : ℕ → WallRep C ℤ}

theorem build [C.Ranked] [C.Coker] [WallFreezeTheory] (hp : g.Scope p)
    {b : HMat ℕ} (hb : (R p).Valid b)
    {c : ℝ} (std : ∀ i, Shifted (W i) (g.l ∪ p) (scale g.l i * c) b) :
    Nonempty (Batch g p W) := by
  choose D q fz using fun i => Frozen.exists_frozen hp hb (std i) (Finset.Subset.refl g.l)
  exact ⟨⟨hp, b, hb, c, std, D, q, fz⟩⟩

theorem build_std [C.Ranked] [C.Coker] [WallFreezeTheory] (hp : g.Scope p)
    (std : ∀ i, (W i).IsRat (g.l ∪ p) (scale g.l i)) :
    Nonempty (Batch g p W) := by
  refine build hp (valid_zero ..) (c := 1) fun i =>
    ⟨(std i).laws, (std i).cover, fun ha => ?_⟩
  rw [(std i).rk ha, mul_one, zero_add]

variable (B : Batch g p W)

theorem rank (i) (ha : (g.dom p).Valid A) :
    ((B.D i).X A).rk = B.c * ((B.b + A.pull g.fold).restr p).detP := by
  rw [(B.frozen i).rank ha, sdiff_self, Finset.bot_eq_empty, Finset.empty_union,
    HMat.add_restr, g.restr_pull_J B.scope.upper, ← HMat.add_restr]
  simp [scale]

theorem strip_rank (i) (ha : (R p).Valid A) :
    ((W i).X (g.strip A i)).rk = B.c * ((B.b + A).restr p).detP := by
  rw [(B.std i).rk (g.strip_valid ha i), Chart.strip, add_left_comm,
    (thin_valid g.l i).on.detP_restr_add_union ((B.valid.add ha).on) B.scope.disj,
    mul_comm (scale ..), ← mul_assoc, mul_assoc B.c, scale_mul_detP_thin, mul_one]

theorem mono [C.Ranked] [WallRayTheory] (a : Leg g) {t : ℚ} (ht : 0 ≤ t)
    (i) (ha : (g.dom p).Valid A) :
    ((B.D i).d (a.wall t i) A).Mono := by
  have step := a.step B.scope ht i
  obtain ⟨u,e⟩ := coord_profile (B.scope.lower a.mem) (B.b + A.pull g.fold)
  have prof : (B.D i).Profile (g.dom p) (Length.loc C) A (a.wall t i).v u
      (B.c * ((B.b + A.pull g.fold).restr (p.erase a.k)).detP) := by
    intro s hs
    change ((B.D i).X _).rk = _
    rw [B.rank i ((g.closed p).step' ha step.ray hs)]
    dsimp only [Leg.wall]
    rw [HMat.add_pull, HMat.smul_pull, ← QMat.sq_mul, a.collapse, ← add_assoc, e, ← mul_assoc]
  have loc := (B.D i).isLocal (g.dom p)
  exact (prof.growsAt (g.closed p) loc ha step.ray).mono (g.closed p) loc
    (B.frozen i).laws (B.frozen i).cover ha step

variable {T : Tower} [C.Linear KB]

/-- Marker on frozen diagonal systems, compatible with input marker. -/
structure Ink (m : ℕ → MarkMap T C) where
  n : ℕ → MarkMap T C
  orig (i : ℕ) : Acts (g.l ∪ p) g.l (W i) (m i)
  acts (i : ℕ) : Acts (g.l ∪ p) g.l (B.D i) (n i)
  comm (i : ℕ) : (m i).Intertwine (g.dom p) (R g.l).Valid (n i) (B.q i)

theorem ink [T.BasicLaws] {m : ℕ → MarkMap T C}
    (ha : ∀ i, Acts (g.l ∪ p) g.l (W i) (m i)) :
    Nonempty (B.Ink m) := by
  choose n acts comm using fun i => (B.frozen i).mark (ha i)
  exact ⟨⟨n, ha, acts, comm⟩⟩

end Batch
end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
