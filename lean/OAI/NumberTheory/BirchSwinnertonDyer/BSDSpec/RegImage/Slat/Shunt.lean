module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.Bank
import Mathlib.Tactic.Abel

/-!
Any nonnegative diagram on a group can be mapped to a finite
bar diagram, compatibly with an augmentation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSDSpec.RegImage.Slat

variable {G : Type}

theorem edge_add (v) (s : Slat G) :
    (add v s).edge = Word.single s - s.edge.map (add v) - s.aug • Word.single (tip v) := by
  simp [edge,bord,Word.map_slip,Word.slip_single]

theorem edge_tip (v : G) : (tip v).edge = 0 := by simp [edge,bord]

theorem cone_aug (v) (w : Word (Slat G)) : (w.map (add v)).run aug = 0 := by
  induction w using Word.induction_on <;> simp [aug, *]

theorem cone_edge (v) (w : Word (Slat G)) :
    (w.map (add v)).bind edge =
      w - (w.bind edge).map (add v) - w.run aug • Word.single (tip v) := by
  induction w using Word.induction_on with
  | single => exact edge_add ..
  | zero => simp
  | add x y hx hy =>
      rw [Word.map_add,Word.add_bind,hx,hy,Word.add_bind,Word.map_add,Word.run_add,add_smul]
      abel
  | neg x hx =>
      rw [Word.map_neg,Word.neg_bind,hx,Word.neg_bind,Word.map_neg,Word.run_neg,neg_smul]
      abel

variable [Group G]

abbrev Profile (G I : Type) := I → Word (Slat G)

/-- Input differential on profiles. -/
def kick (D : Dia (SingleObj G)) (x : Profile G D.I) (i : D.I) : Word (Slat G) :=
  (D.δ i).bind (fun p => (x p.1).map (tag p.2))

theorem kick_kick (D : Dia (SingleObj G)) (x : Profile G D.I) (i) :
    kick D (kick D x) i = 0 := by
  let f : (Σ j, D.X i ⟶ D.X j) → Word (Slat G) := fun p => (x p.1).map (tag p.2)
  have h : (((D.δ ≫ₘ D.δ) i).bind f) = 0 := by rw [D.δδ]; rfl
  unfold kick
  simp_rw [Word.map_bind,Word.map_map,tag_tag]
  exact h

variable {D : Dia (SingleObj G)}

structure Match (a : D.Coda 0) (x : Profile G D.I) (i : D.I) : Prop where
  deg : (x i).All (fun s => (s.len : ℤ) = D.deg i)
  aug : (x i).run Slat.aug = a.val i
  edge : (x i).bind Slat.edge = kick D x i

private lemma lower (D : Dia (SingleObj G)) (i) :
    (D.δ i).All (fun p => D.deg p.1 < D.deg i ∧ D.deg i = D.deg p.1 + 1) :=
  (D.δ_deg i).mono (fun p e => by
    change D.deg i = D.deg p.1 + 1 at e
    exact ⟨by omega,e⟩)

theorem kick_congr (D : Dia (SingleObj G)) {x y : Profile G D.I} (i : D.I)
    (h : ∀ j, D.deg j < D.deg i → x j = y j) :
    kick D x i = kick D y i :=
  (lower D i).bind_congr (fun _ hj => congrArg (Word.map · _) (h _ hj.1))

theorem row (a : D.Coda 0) (x : Profile G D.I) (i : D.I)
    (low : ∀ j, D.deg j < D.deg i → Match a x j) :
    ∃ z, ∀ y : Profile G D.I, y i = z → kick D y i = kick D x i → Match a y i := by
  have ak : (kick D x i).run aug = 0 := by
    rw [kick,Word.run_bind]
    refine Eq.trans ((lower D i).congr ?_) (a.closed_val i)
    intro p hp
    rw [Word.run_map]
    simp_rw [aug_tag]
    exact (low p.1 hp.1).aug
  have ek : (kick D x i).bind edge = 0 := by
    rw [kick,Word.bind_bind]
    refine Eq.trans ((lower D i).bind_congr ?_) (kick_kick D x i)
    intro p hp
    rw [← (low p.1 hp.1).edge, Word.bind_map, Word.map_bind]
    simp_rw [edge_tag]
  have on : (kick D x i).All (fun s => (s.len:ℤ)+1 = D.deg i) := by
    refine (lower D i).bind (fun p hp => ?_)
    have h := low p.1 hp.1
    refine h.deg.map (fun s e => ?_)
    rw [hp.2,len_tag,e]
  let v : G := 1
  refine ⟨(kick D x i).map (add v) + a.val i • Word.single (tip v), fun y hy k => ?_⟩
  constructor <;> rw [hy]
  · refine .add (on.map fun _ hs => hs) ?_
    by_cases e : a.val i = 0
    · rw [e,zero_smul]; exact .zero
    rw [a.deg_val i e]
    apply Word.All.zsmul; exact .single rfl
  · rw [Word.run_add, cone_aug]
    simp [aug]
  · rw [k, Word.add_bind, cone_edge, ak, ek]
    simp [edge_tip]

theorem fill (a : D.Coda 0) (n : ℕ) (nn : ∀ i, 0 ≤ D.deg i) :
    ∃ x : Profile G D.I, ∀ i, D.deg i < n → Match a x i := by
  classical
  induction n with
  | zero =>
    exact ⟨fun _ => 0, fun i h => by specialize nn i; omega⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    have step (i) (h : D.deg i = n) :=
      row a x i (fun j hj => hx _ (by omega))
    choose z hz using step
    let y i := if h : D.deg i = n then z i h else x i
    refine ⟨y, fun i hi => ?_⟩
    have e : kick D y i = kick D x i :=
      kick_congr D i fun _ _ => _root_.dite_eq_right (by omega)
    by_cases h : D.deg i = n
    · exact hz i h y (_root_.dite_eq_left h) e
    have g : y i = x i := _root_.dite_eq_right h
    have p := hx i (by omega)
    constructor <;> rw [g]
    · exact p.deg
    · exact p.aug
    · rw [e]; exact p.edge

namespace Bank

variable (B : Bank G)

theorem shunt (a : D.Coda 0) (x : Profile G D.I) (h : ∀ i, Match a x i)
    (k : ∀ i, (x i).All (fun t => t.core ∈ B.set)) :
    ∃ u : D ⟶ᵈ B.dia, B.coda.fetch u = a := by
  have row (i) : ∃ w : Word (Σ s, D.X i ⟶ B.obj s),
      w.All (fun p => D.deg i = B.deg p.1 + 0) ∧ w.map B.mark = x i := by
    apply (((h i).deg).and (k i)).lift
    rintro t ⟨d,e⟩
    refine ⟨⟨⟨_,e⟩,t.head⟩,?_,tag_core _⟩
    change D.deg i = (t.core.len:ℤ) + 0
    rw [core,len_tag,d,add_zero]
  choose m mg eq using row
  refine ⟨.quick₀ m mg ?_,?_⟩
  · funext i
    apply Word.map_injective B.mark_inj
    change (D.δ i).bind (fun p => (m p.1).map (fun q => q.1.val.tag ((q.2:G)*p.2))) =
      (m i).bind (fun p => (B.dia.δ p.1).map (fun q => q.1.val.tag ((q.2:G)*p.2)))
    refine Eq.trans (b := ((m i).map B.mark).bind edge) ?_ (Eq.symm ?_)
    swap
    · rw [Word.bind_map]
      exact congrArg (m i).bind (funext fun p => B.worn B.worn_dia p.1 p.2)
    rw [eq,(h i).edge,kick]
    simp_rw [← eq,Word.map_map,mark,tag_tag]
  · apply Dia.Coda.ext
    intro i
    rw [Dia.Coda.fetch_val,← (h i).aug,← eq,Word.run_map]
    change (m i).run (fun p => B.coda.val p.1) = _
    simp_rw [B.val_coda,mark,aug_tag]

open BSD.P6.PathMark.Character in
theorem closure_le {S : Set (Slat G)} (hs : S.Finite)
    (hh : ∀ s ∈ S, s.head = 1)
    {d} (bd : ∀ s ∈ S, s.len ≤ d) :
    ∃ C : Bank G, S ⊆ C.set ∧ C.LE d := by
  let R s := core '' {t : Slat G | Touches s t}
  have lt : ∀ s t, t ∈ R s → t.len < s.len := by
    rintro s _ ⟨t,ht : Touches _ _,rfl⟩
    rw [len_core,ht.len]
    exact Nat.lt_succ_self _
  let P (s : Slat G) := s.head = 1 ∧ s.len ≤ d
  have step : ∀ s t, t ∈ R s → P s → P t := by
    intro s t h p
    refine ⟨?_,(lt _ _ h).le.trans p.2⟩
    obtain ⟨_,_,rfl⟩ := h
    exact head_core _
  obtain ⟨T,i,f,g,r⟩ := closure_finite len R (fun s => (touches_finite s).image _)
    lt step (hs.insert (tip 1))
    (by rintro s (rfl|h); exact ⟨rfl,Nat.zero_le _⟩; exact ⟨hh _ h,bd _ h⟩)
  let C : Bank G := {
    set := T
    fin := f
    normal := fun _ h => (g _ h).1
    faces := fun _ hs _ ht => r _ hs ⟨_,ht,rfl⟩
    base := i (.inl rfl)
    closed := fun _ hs _ ht => r _ hs ⟨_,touches_bord ht,rfl⟩ }
  exact ⟨C,fun _ h => i (.inr h),fun _ h => (g _ h).2⟩

theorem enclose {S : Set (Slat G)} (hs : S.Finite)
    (hh : ∀ s ∈ S, s.head = 1) :
    ∃ C : Bank G, S ⊆ C.set := by
  obtain ⟨_,h⟩ := (hs.image len).bddAbove
  obtain ⟨C,i,_⟩ := closure_le hs hh (fun _ h' => h ⟨_,h',rfl⟩)
  exact ⟨C,i⟩

theorem both (C : Bank G) : ∃ A, B.Into A (.id G) ∧ C.Into A (.id G) := by
  obtain ⟨A,i⟩ := enclose (B.fin.union C.fin)
    (fun s h => h.elim (B.normal s) (C.normal s))
  exact ⟨A,B.into_id A (fun _ h => i (.inl h)),C.into_id A (fun _ h => i (.inr h))⟩

theorem lands {H : Type} [Group H] (f : G →* H) :
    ∃ A, B.Into A f := by
  obtain ⟨A,i⟩ := enclose (B.fin.image (Slat.map f))
    (by rintro _ ⟨s,h,rfl⟩; rw [head_map,B.normal _ h,map_one])
  exact ⟨A,fun s => i ⟨_,s.prop,rfl⟩⟩

theorem lifts (a : D.Coda 0) (nn : ∀ i, 0 ≤ D.deg i) :
    ∃ (C : Bank G) (u : D ⟶ᵈ C.dia), C.coda.fetch u = a := by
  obtain ⟨d,h⟩ := (Set.finite_range D.deg).bddAbove
  obtain ⟨x,hx⟩ := fill a (d.toNat + 1) nn
  replace hx i := hx i (by have e : D.deg i ≤ d := h ⟨i,rfl⟩; omega)
  obtain ⟨C,k⟩ := enclose ((Set.finite_iUnion (fun i => (x i).finite_support)).image core)
    (by rintro _ ⟨_,_,rfl⟩; exact head_core _)
  exact ⟨C,C.shunt a x hx (fun i => Word.all_iff.mpr fun _ h =>
    k ⟨_,Set.mem_iUnion.mpr ⟨i,h⟩,rfl⟩)⟩

end Bank
end BSDSpec.RegImage.Slat

end OAI.NumberTheory.BirchSwinnertonDyer
