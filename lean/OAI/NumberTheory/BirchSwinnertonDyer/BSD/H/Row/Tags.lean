module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Market
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RecordPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Diagonal

/-!
# Endpoint tags and triangular inequality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Filter Topology
open scoped Classical ENNReal

variable {P K : Type} [Field K]

section

variable {I Λ : Type} [Finite I] [Fintype Λ]

-- Record price and a finite tagged layout.
private theorem pack (p : TF P K) (s : Finset P) (hs : s.Nonempty)
    (a : Factor P K Λ) (hall : ∀ x ∈ s, a.Holds x id)
    (c : Λ → WithBot ℝ)
    (hc : ∀ l, (Factor.pull (fun _ : Unit => l) a).price p = wbIncl (c l))
    (m : Layout P I) (hm : m.fmt.On s)
    (b : Λ → I → K) (e : a = .of m b) :
    a.price p = wbIncl (lse (p.width s) c) := by
  subst a
  have h : (fun l => p.eval m (b l)) = c := by
    funext l
    apply wbIncl.injective
    simpa [Factor.price_of, TF.price_eq_eval,finsum_unique] using hc l
  rw [Factor.price_of,TF.price_eq_eval, ← h]
  simp_rw [finsum_eq_sum_of_fintype]
  congr 1
  exact p.eval_sum s hs hm b fun x hx _ _ hx' _ _ hr ht =>
    (Factor.holds_of m b).mp (hall x hx) hr ht hx'

private theorem full_tag (p : TF P K) (s : Finset P) (hs : s.Nonempty)
    (m : Layout P I) (hm : m.fmt.On s) (b : Λ → I → K) :
    ((Factor.of m b * ∏ x ∈ s, Factor.record x id).price p)
      = wbIncl (lse (p.width s) (fun l => p.eval m (b l))) := by
  have e := congrArg (fun z : Factor P K Λ => Factor.of m b * z)
    (Factor.prod_record s id)
  rw [Factor.of_mul] at e
  refine pack p s hs _ ?_ _ ?_ _ (hm.prod (Format.legs_on fun x => x.property)) _ e
  · intro x hx
    exact Factor.record_dvd_iff.mp
      ((Finset.dvd_prod_of_mem (fun x => Factor.record x id : P → Factor P K Λ) hx).trans (dvd_mul_left _ _))
  · intro l
    simp [Factor.price_of,TF.price_eq_eval,finsum_unique]


-- Partial tags. Cost is controlled by width difference.
private theorem half_tag (p : TF P K) (hl : p.Large) (s t : Finset P)
    (hst : t ⊆ s) (ht : t.Nonempty)
    (f : Format P I) (hf : f.On s) (x y : I → K)
    (h : ∀ q ∈ t, ∀ i k, x i ≠ 0 → y k ≠ 0 → ¬ f.agrees q i k) :
    lse (p.width s) (cond · (p.on f x) (p.on f y)) ≤
      p.on f (x+y) + ↑((p.width s - p.width t) * Real.log 2) := by
  let b := (cond · x y)
  have ht' : ∀ q ∈ t, (Factor.of (f.layout 0) b).Holds q id := by
    intro q hq
    rw [Factor.holds_of]
    rintro (_|_) (_|_) i k hi hk e
    · rfl
    · exact (h q hq _ _ hk hi (f.symm e)).elim
    · exact (h q hq _ _ hi hk e).elim
    · rfl
  have g := Factor.price_copy hl t s ht ht'
  rw [Finset.union_eq_left.mpr hst,
    full_tag p s (ht.mono hst) _ hf _,Factor.price_of, TF.price_eq_eval] at g
  simp only [TF.eval_const,WithBot.coe_zero,add_zero,finsum_eq_sum_of_fintype,
    Fintype.sum_bool] at g
  have e : (fun l => p.on f (b l)) = (cond · (p.on f x) (p.on f y)) := by
    funext l; cases l <;> rfl
  rw [← e]
  apply wbIncl.le_iff_le.mp
  rw [wbIncl_add, wbIncl_coe]; simpa using! g


private theorem face (p : TF P K) (f : Format P I)
    (w : I → ℤ) (hw : f.ASep w) (x y : I → K)
    (hx : ∀ i, x i ≠ 0 → w i = 0) (hy : ∀ i, y i ≠ 0 → w i < 0) :
    p.on f x ≤ p.on f (x+y) := by
  have h i (hi : (x+y) i ≠ 0) : w i ≤ 0 := by
    by_cases e : x i = 0
    · exact (hy i (by simpa [e] using hi)).le
    · exact (hx i e).le
  have e : {i | w i = 0}.indicator (x+y) = x := by
    funext i
    by_cases hi : w i = 0
    · have : y i = 0 := by_contra fun g => (hy i g).ne hi
      simp [hi,this]
    · have : x i = 0 := by_contra fun g => hi (hx i g)
      simp [hi,this]
  simpa [e,TF.price_eq_eval] using p.price_face (f.layout 0) (x+y) w 0 hw h

end


open Mat

variable {J : Type} {A B C D : Shape J}

namespace Deck

/-- A sum-shaped deck distinguishes the two blocks at a point. -/
def Tagged (F : Deck P (A+B)) (p : P) : Prop :=
  ∀ j a b, ¬ F.agrees j p (.inl a) (.inr b)

/-- Block sum of decks with tag. -/
structure Stack (X : Deck P A) (Y : Deck P B) (F : Deck P (A+B)) (p : P) : Prop where
  inl : X.Inlay F (fun _ => Sum.inl)
  inr : Y.Inlay F (fun _ => Sum.inr)
  tagged : F.Tagged p

variable {X : Deck P A} {Y : Deck P B} {F : Deck P (A+B)} {p : P}

theorem Tagged.map {Q : Type} (h : F.Tagged p) (u : P → Q) :
    (F.map u).Tagged (u p) :=
  fun j a b e => h j a b (e p rfl)

theorem Stack.map {Q : Type} (h : X.Stack Y F p) (u : P → Q) :
    (X.map u).Stack (Y.map u) (F.map u) (u p) :=
  ⟨h.inl.map _,h.inr.map _,h.tagged.map _⟩

private theorem Tagged.labels (h : F.Tagged p) (j) (m : ℤ) :
    ∃ l : F.env j → ℤ, (F.fmt j).ASep l ∧
      (∀ a, l (F.code j (.inl a)) = 0) ∧
      (∀ b, l (F.code j (.inr b)) = m) := by
  let P i := ∃ a, (F.fmt j).agrees p (F.code j (.inl a)) i

  refine ⟨fun i => if P i then 0 else m, Format.Local.asep (p:=p) ?_, ?_, ?_⟩
  · intro i k e
    refine if_congr (exists_congr (fun a => ⟨fun g => ?_,fun g => ?_⟩)) rfl rfl
    · exact (F.fmt j).trans g e
    · exact (F.fmt j).trans g ((F.fmt j).symm e)
  · exact fun a => _root_.ite_eq_left ⟨_,(F.fmt j).refl ..⟩
  · exact fun b => _root_.ite_eq_right (fun ⟨a,e⟩ => h j a b e)

theorem exists_label {x : Mat A B K} {j i k} (h : X.pad Y x j i k ≠ 0) :
    ∃ a b, X.code j a = i ∧ Y.code j b = k ∧ x j a b ≠ 0 := by
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := X.pad_support Y h
  rw [pad_apply] at h
  exact ⟨a,b,rfl,rfl,h⟩

variable {G : Deck P (C+D)} {q : P}

-- upper triangular downgrade.
theorem Tagged.face_le (hf : F.Tagged p) (hg : G.Tagged q)
    (π : J → TF P K) (x : Mat A C K) (y : Mat B D K) (z : Mat A D K) :
    F.cost G π (bidi x y) ≤ F.cost G π (block x z 0 y) := by
  have e : block x z 0 y = bidi x y + block 0 z 0 0 := by
    apply ext_rows <;> apply ext_cols <;> simp

  intro j
  obtain ⟨l,hl,ll,lr⟩ := hf.labels j 1
  obtain ⟨r,hr,rl,rr⟩ := hg.labels j (-1)
  rw [e,cost,cost]
  unfold tensor
  rw [pad_add]
  refine face _ ((F.fmt j).prod (G.fmt j)) (fun i => l i.1 + r i.2) (hl.fst.add hr.snd)
    _ (fun i => F.pad G (block 0 z 0 0) j i.1 i.2) ?_ ?_
  · rintro ⟨i,k⟩ h
    obtain ⟨a,b,rfl,rfl,hh⟩ := exists_label h
    rcases a with _|_ <;> rcases b with _|_ <;>
      first | exact (hh rfl).elim | simp [ll,lr,rl,rr]
  · rintro ⟨i,k⟩ h
    obtain ⟨a,b,rfl,rfl,hh⟩ := exists_label h
    rcases a with _|_ <;> rcases b with _|_ <;>
      first | exact (hh rfl).elim | simp [ll,rr]


-- Price of block sum lower bound.
variable {U : Deck P C} {V : Deck P D}

theorem Stack.inlay_l (hf : X.Stack Y F p) (hg : U.Stack V G q)
    (π : J → TF P K) (x : Mat A C K) :
    F.cost G π (bidi x 0) = X.cost U π x := by
  have e : bidi x (0 : Mat B D K) = Mat.inl A B K ◆ x ◆ fst C D K := by
    apply ext_rows <;> simp
  rw [e]; exact cost_inlay π hf.inl hg.inl x

theorem Stack.inlay_r (hf : X.Stack Y F p) (hg : U.Stack V G q)
    (π : J → TF P K) (y : Mat B D K) :
    F.cost G π (bidi 0 y) = Y.cost V π y := by
  have e : bidi (0 : Mat A C K) y = Mat.inr A B K ◆ y ◆ snd C D K := by
    apply ext_rows <;> simp
  rw [e]; exact cost_inlay π hf.inr hg.inr y

private theorem bidi_add (x : Mat A C K) (y : Mat B D K) :
    bidi x y = bidi x 0 + bidi 0 y := by
  apply ext_rows <;> simp


private theorem LL {j i k} {x : Mat A C K}
    (h : F.pad G (bidi x 0) j i k ≠ 0) :
    ∃ a c, i = F.code j (.inl a) ∧ k = G.code j (.inl c) := by
  obtain ⟨a,c,rfl,rfl,h'⟩ := exists_label h
  rcases a with _|_ <;> rcases c with _|_
  · exact ⟨_,_,rfl,rfl⟩
  all_goals exact (h' rfl).elim

private theorem RR {j i k} {y : Mat B D K}
    (h : F.pad G (bidi 0 y) j i k ≠ 0) :
    ∃ b d, i = F.code j (.inr b) ∧ k = G.code j (.inr d) := by
  obtain ⟨b,d,rfl,rfl,h'⟩ := exists_label h
  rcases b with _|_ <;> rcases d with _|_ <;>
    first | exact ⟨_,_,rfl,rfl⟩ | exact (h' rfl).elim

private theorem Stack.cost_bidi (hf : X.Stack Y F p) (hg : U.Stack V G q)
    (π : J → TF P K) (j) (hl : (π j).Large) (t : Finset P)
    (hp : p ∈ t) (hq : q ∈ t) (hf' : F.On j t) (hg' : G.On j t)
    (x : Mat A C K) (y : Mat B D K) :
    lse ((π j).width t) (cond · (X.cost U π x j) (Y.cost V π y j)) ≤
      F.cost G π (bidi x y) j + ↑(((π j).width t - (π j).dist p q) * Real.log 2) := by

  rw [← hf.inlay_l hg, ← hf.inlay_r hg, bidi_add x y, ← TF.width_pair]
  unfold cost tensor
  rw [pad_add]
  refine half_tag _ hl _ _ (by simp [Finset.insert_subset_iff,hp,hq]) (by simp) _ (hf'.prod hg') _ _ ?_
  rintro r hr ⟨i,k⟩ ⟨i',k'⟩ hx hy e
  obtain ⟨a,c,rfl,rfl⟩ := LL hx
  obtain ⟨b,d,rfl,rfl⟩ := RR hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact hf.tagged j a b e.1
  · exact hg.tagged j c d e.2

end Deck

namespace Market

/-- Edge support including endpoints. -/
def Edge (m : Market J P K) (p q : P) (F : Deck P A) (G : Deck P B) (d : ℝ) : Prop :=
  ∃ T : J → Finset P,
    (∀ᶠ j in m.u, p ∈ T j ∧ q ∈ T j ∧ F.On j (T j) ∧ G.On j (T j) ∧
      (m.p j).Large ∧ (m.p j).dist p q = d) ∧
    Tendsto (fun j => (m.p j).width (T j)) m.u (𝓝 d)

variable {m : Market J P K} {p q : P} {d : ℝ} {s : J → ℝ}

theorem Edge.band {F : Deck P A} {G : Deck P B}
    (h : m.Edge p q F G d) : m.Band F G d := by
  obtain ⟨T,on,lim⟩ := h
  exact ⟨T,on.mono (fun _ hj => ⟨hj.2.2.1,hj.2.2.2.1⟩),lim⟩

variable {X : Deck P A} {Y : Deck P B} {F : Deck P (A+B)}
    {U : Deck P C} {V : Deck P D} {G : Deck P (C+D)}

theorem Edge.bidi (h : m.Edge p q F G d) (hd : 0 < d)
    (hf : X.Stack Y F p) (hg : U.Stack V G q)
    (x : Mat A C K) (y : Mat B D K) :
    m.w d s F G (bidi x y) = m.w d s X U x + m.w d s Y V y := by

  apply le_antisymm
  · unfold w
    rw [Deck.bidi_add x y, ← hf.inlay_l hg, ← hf.inlay_r hg]
    exact h.band.add_le hd ..
  · obtain ⟨T,on,lim⟩ := h
    have h0 : Tendsto (fun j => ((m.p j).width (T j) - d) * Real.log 2) m.u (𝓝 0) := by
      simpa using (lim.sub_const d).mul_const (Real.log 2)
    unfold w
    rw [← weight_add_zero (x:=F.cost _ _ _) h0, ← weight_lse_bool hd lim]
    apply weight_mono' hd.le
    filter_upwards [on] with j ⟨hp,hq,hf',hg',hl,he⟩
    rw [← he]
    exact hf.cost_bidi hg _ j hl _ hp hq hf' hg' x y

theorem Edge.block (h : m.Edge p q F G d) (hd : 0 < d)
    (hf : X.Stack Y F p) (hg : U.Stack V G q)
    (x : Mat A C K) (y : Mat B D K) (z : Mat A D K) :
    m.w d s X U x + m.w d s Y V y ≤ m.w d s F G (block x z 0 y) := by
  rw [← h.bidi hd hf hg]
  exact weight_mono hd.le (hf.tagged.face_le hg.tagged m.p x y z)

end Market
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
