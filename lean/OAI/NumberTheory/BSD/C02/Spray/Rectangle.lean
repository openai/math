module
public import OAI.NumberTheory.BSD.C02.Spray.Fare

/-!
Rectangle tag face argument for a single row type.

If the lower-left contraction vanishes, the main diagonal is a minimum face;
if both off-diagonal contractions vanish, the diagonal is the entire sum.
These will yield the grade and direct sum laws via the ink's sharpness.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

namespace SprayRoom

open Format Filter
open scoped Classical

variable {K : Type} [Field K] {A B : Slot}

structure Rectangle (K : Type) (A B : Slot) where
  j : ℝ
  t : Finset Arena2
  ne : t.Nonempty
  x : Spit K A
  x' : Spit K A
  y : Spray K B A
  y' : Spray K B A

namespace Rectangle
variable (r : Rectangle K A B)

abbrev fmt := Spray.field r.j (r.x.merge r.t r.ne r.x') (r.y.merge r.t r.ne r.y')

abbrev data : r.fmt → B → K := Spray.contract _ _ _

def lo : r.fmt → B → K
  | (.inl a, .inl b) => Spray.contract r.j r.x r.y (a,b)
  | _ => 0

def hi : r.fmt → B → K
  | (.inr a, .inr b) => Spray.contract r.j r.x' r.y' (a,b)
  | _ => 0

lemma match_lo :
    (Spray.field r.j r.x r.y).Match r.fmt (Spray.contract _ _ _) r.lo := by
  apply (((emb_direct_inl ..).map (·+wall _)).prod (emb_direct_inl ..)).match_of
  · exact fun _ => rfl
  · rintro ⟨a|a,b|b⟩ h
    · exact ⟨(a,b),rfl⟩
    all_goals exact (h rfl).elim

lemma match_hi :
    (Spray.field r.j r.x' r.y').Match r.fmt (Spray.contract _ _ _) r.hi := by
  apply (((emb_direct_inr ..).map (·+wall _)).prod (emb_direct_inr ..)).match_of
  · exact fun _ => rfl
  · rintro ⟨a|a,b|b⟩ h
    rotate_left 3
    · exact ⟨(a,b),rfl⟩
    all_goals exact (h rfl).elim

private def sign {X Y : Type} (b : ℝ) : X ⊕ Y → ℝ := Sum.elim (fun _ => b) (fun _ => 0)

private lemma sign_eq {F G : Format Arena2} {s : Finset Arena2} {ne : s.Nonempty}
    {v : Arena2} (hv : v ∈ s) (b : ℝ) :
    ∀ i k : F ⊕ G, (F.direct G s ne).rel v i k → sign b i = sign b k := by
  rintro (a|a) (c|c) h
  · rfl
  · exact ((rel_direct_inl_inr ..).mp h (.inl hv)).elim
  · exact ((rel_direct_inr_inl ..).mp h (.inl hv)).elim
  · rfl

lemma face (h : Spray.contract r.j r.x' r.y = 0) :
    ∃ w : r.fmt → ℝ, r.fmt.view.Score w ∧
      (∀ z, r.data z ≠ 0 → 0 ≤ w z) ∧
      ∀ z, (r.lo+r.hi) z = if w z = 0 then r.data z else 0 := by
  refine ⟨fun i => sign 1 i.1 + sign (-1) i.2, ?_,?_,?_⟩
  · obtain ⟨v,hv⟩ := r.ne
    apply ExtendedRiemannHypothesis.View.Score.add
    · apply ExtendedRiemannHypothesis.View.Score.site (v + wall r.j)
      exact fun i k e => sign_eq (ne := r.ne) hv _ _ _ (e.1 _ rfl)
    · apply ExtendedRiemannHypothesis.View.Score.site v
      exact fun i k e => sign_eq (ne := r.ne) hv _ _ _ e.2
  · rintro ⟨a|a,b|b⟩ z <;> simp [sign]
    exact (z (congrFun h (a,b))).elim
  · rintro ⟨a|a,b|b⟩ <;> simp [sign, lo, hi] <;> rfl

lemma diag (h : Spray.contract r.j r.x' r.y = 0) (h' : Spray.contract r.j r.x r.y' = 0) :
    r.lo + r.hi = r.data := by
  apply funext
  rintro ⟨a|a,b|b⟩ <;> simp [lo, hi]
  · rfl
  · exact (congrFun h' (a,b)).symm
  · exact (congrFun h (a,b)).symm
  · rfl

lemma strip {s : Finset Arena2} (e : ∀ v, v ∈ s ↔
      (∃ a ∈ r.t, v = a + wall r.j) ∨ v ∈ r.t)
    (hz : 0 ∈ r.t)
    (hx : r.x.fmt.supp ⊆ ↑r.t) (hx' : r.x'.fmt.supp ⊆ ↑r.t)
    (hy : r.y.fmt.supp ⊆ ↑r.t) (hy' : r.y'.fmt.supp ⊆ ↑r.t) :
    0 ∈ s ∧ wall r.j ∈ s ∧ r.fmt.supp ⊆ ↑s ∧
      ∀ v ∈ s, ∀ i k, r.lo i ≠ 0 → r.hi k ≠ 0 → ¬r.fmt.rel v i k := by
  refine ⟨(e _).mpr (.inr hz), (e _).mpr (.inl ⟨_,hz,(zero_add _).symm⟩), ?_,?_⟩
  · simp only [fmt,Spray.field,Spray.merge,Spray.offset,Spray.map,supp_mul,supp_map,supp_direct]
    rintro v (⟨a,ha,rfl⟩|hv)
    · exact (e _).mpr (.inl ⟨_,Set.union_subset le_rfl (Set.union_subset hx hx') ha,rfl⟩)
    · exact (e _).mpr (.inr (Set.union_subset le_rfl (Set.union_subset hy hy') hv))
  · rintro v hvs ⟨a|a,b|b⟩ k h
    case inl.inl =>
      rcases k with ⟨c|c,d|d⟩ <;> intro h'
      case inr.inr =>
        intro f
        rcases (e v).mp hvs with ⟨v,hv,rfl⟩|hv
        · exact (rel_direct_inl_inr ..).mp (f.1 _ rfl) (.inl hv)
        · exact (rel_direct_inl_inr _ _ _ r.ne ..).mp f.2 (.inl hv)
      all_goals exact (h' rfl).elim
    all_goals exact (h rfl).elim

end Rectangle

universe u
variable {I : Type u} {c : Canvas I K} {D : Catalog Arena2} {p : Ink c D}
variable {j : ℝ} {A : Row I}

theorem corner (hp : p.Sharp j) (r : Rack D)
    (x x' : Mist c.U K 1 A) (y y' : Mist c.U K r.slot A)
    (h : ∀ᶠ i in c.U, Spray.contract j (x' i) (y i) = 0) :
    ∃ t : Tags c.U,
      let T := Stream.pairTile r j (x.merge t x') (y.merge t y')
      ∃ a b : ∀ i, T.fmt i → r → K,
        (∀ i, let U := Stream.pairTile r j x y
              (U.fmt i).Match (T.fmt i) (U.data i) (a i)) ∧
        (∀ i, let U := Stream.pairTile r j x' y'
              (U.fmt i).Match (T.fmt i) (U.data i) (b i)) ∧
        (∀ᶠ i in c.U, ∃ w : T.fmt i → ℝ, (T.fmt i).view.Score w ∧
          (∀ z, T.data i z ≠ 0 → 0 ≤ w z) ∧
          ∀ z, (a+b) i z = if w z = 0 then T.data i z else 0) ∧
        p.val (R := r) ⟨T.fmt,a+b⟩ = Cost.soft2 (fun i => HeckeWeil.T.width (t.strip j i))
          (p.val (R := r) ⟨T.fmt,a⟩) (p.val (R := r) ⟨T.fmt,b⟩) ∧
        (∀ᶠ i in c.U, Spray.contract j (x i) (y' i) = 0 → (a+b) i = T.data i) := by
  let t := Tags.union 0 ((x.tags.union x'.tags).union (y.tags.union y'.tags))
  let g (i : I) : Rectangle K (A i) r.slot :=
    ⟨j,t.sites i,t.ne i,x i,x' i,y i,y' i⟩
  refine ⟨t,fun i => (g i).lo,fun i => (g i).hi,fun i => (g i).match_lo, fun i => (g i).match_hi,
    h.mono (fun i => (g i).face),
    hp.direct _ (t.bounded_strip j) _ _ _ (.of_forall fun i => ?_),
    h.mono (fun i => (g i).diag)⟩
  apply (g i).strip (t.mem_strip _ _)
  · exact Finset.mem_union_left _ (Tags.mem_zero (U := c.U) i)
  all_goals simp only [g,t,Tags.sites_union]
  · exact fun _ hz => .inr (.inl (.inl (x.supp_tags i hz)))
  · exact fun _ hz => .inr (.inl (.inr (x'.supp_tags i hz)))
  · exact fun _ hz => .inr (.inr (.inl (y.supp_tags i hz)))
  · exact fun _ hz => .inr (.inr (.inr (y'.supp_tags i hz)))

end SprayRoom
end OAI.NumberTheory.BSD.C02
