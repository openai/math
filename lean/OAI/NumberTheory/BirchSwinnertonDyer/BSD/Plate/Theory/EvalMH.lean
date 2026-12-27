module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Complex

/-!
# Totalization of theories of mixed Hodge complexes

This uses the chain-level criterion for purity of a layer. In fact, layers are
direct sums of column layers: the horizontal differential is absent, since
it strictly lowers weight.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace Theory

open Dia

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n r : ℤ}
  {T U V : Theory C}
  {R S : Type} [CommRing R] [CommRing S]
  {s : T.Sub} {t : U.Sub}
  {w : T.Weight} {v : U.Weight}

namespace Weight

private lemma mem_congr {A : DG} {s : A.Sub} {x y} (h : x - y ∈ s) :
    x ∈ s ↔ y ∈ s :=
  ⟨fun hx => by simpa using s.sub_mem hx h, fun hy => by simpa using s.add_mem h hy⟩

private lemma tw_mem_iff {A : DG} (s : A.Sub) {i x} : tw i x ∈ s ↔ x ∈ s :=
  ⟨fun h => by simpa using s.tw_mem h i, fun h => s.tw_mem h i⟩

lemma d_mem_low_iff {x} (hx : x ∈ w.eval D r) :
    (D.eval T).d x ∈ w.eval D (r-1) ↔
      ∀ i, (T.obj (D.X i)).d (D.get T x i) ∈ (w (r + D.deg i - 1)).obj (D.X i) := by
  rw [mem_eval]
  refine forall_congr' fun i => ?_
  rw [sub_add_eq_add_sub, mem_congr (w.d_error hx i), tw_mem_iff]

lemma node_eval_iff {x} :
    (w.eval D r).Node (w.eval D (r-1)) n x ↔
      ∀ i, ((w (r + D.deg i)).obj (D.X i)).Node
        ((w (r + D.deg i - 1)).obj (D.X i)) (n - D.deg i) (D.get T x i) := by
  constructor
  · intro h i
    exact ⟨(D.eval_deg_iff T).mp h.deg i, mem_eval.mp h.mem i,
      (d_mem_low_iff h.mem).mp h.d i⟩
  · intro h
    have hx : x ∈ w.eval D r := mem_eval.mpr fun i => (h i).mem
    exact ⟨(D.eval_deg_iff T).mpr (fun i => (h i).deg), hx,
      (d_mem_low_iff hx).mpr (fun i => (h i).d)⟩

lemma sub_d_mem_low_iff {x y} (hy : y ∈ w.eval D r) :
    x - (D.eval T).d y ∈ w.eval D (r-1) ↔
      ∀ i, D.get T x i - (T.obj (D.X i)).d (tw (D.deg i) (D.get T y i))
        ∈ (w (r + D.deg i - 1)).obj (D.X i) := by
  rw [mem_eval]
  refine forall_congr' fun i => ?_
  rw [sub_add_eq_add_sub, map_sub, Pi.sub_apply, map_tw]
  symm
  apply mem_congr
  rw [sub_sub_sub_cancel_left]
  exact w.d_error hy i

lemma thin_eval_iff {x} :
    (w.eval D r).Thin (w.eval D (r-1)) x ↔
      ∀ i, ((w (r + D.deg i)).obj (D.X i)).Thin
        ((w (r + D.deg i - 1)).obj (D.X i)) (D.get T x i) := by
  constructor
  · rintro ⟨y, hy, h⟩ i
    exact ⟨_, DG.Sub.tw_mem _ (mem_eval.mp hy i) _, (sub_d_mem_low_iff hy).mp h i⟩
  · intro h
    choose y hy h using h
    let z := D.pack T fun i => tw (D.deg i) (y i)
    have hz : z ∈ w.eval D r := pack_mem.mpr fun i => DG.Sub.tw_mem _ (hy i) _
    refine ⟨z,hz,(sub_d_mem_low_iff hz).mpr (fun i => ?_)⟩
    simp only [z, get_pack, tw_tw]
    exact h i

lemma taut_eval
    (h : ∀ i, ((w (r + D.deg i)).obj (D.X i)).Taut
      ((w (r + D.deg i - 1)).obj (D.X i)) (s.obj (D.X i))) :
    (w.eval D r).Taut (w.eval D (r-1)) (s.eval D) := by
  intro n x nx fx tx
  choose y hy fy dy ty using fun i =>
    h i _ _ (node_eval_iff.mp nx i) (Sub.mem_eval.mp fx i) (thin_eval_iff.mp tx i)
  let z := D.pack T fun i => tw (D.deg i) (y i)
  have hz : z ∈ w.eval D r := pack_mem.mpr fun i => DG.Sub.tw_mem _ (hy i) _
  refine ⟨z,hz,Sub.pack_mem.mpr (fun i => DG.Sub.tw_mem _ (fy i) _),
    (D.eval_deg_iff T).mpr (fun i => ?_), (sub_d_mem_low_iff hz).mpr (fun i => ?_)⟩
  · rw [sub_right_comm]
    simpa only [z, get_pack] using (dy i).tw (D.deg i)
  · simp only [z, get_pack, tw_tw]
    exact ty i

lemma knots_eval (F G : ℤ → T.Sub)
    (h : ∀ i, ((w (r + D.deg i)).obj (D.X i)).Knots
      ((w (r + D.deg i - 1)).obj (D.X i)) (r + D.deg i)
      (fun p => (F p).obj (D.X i)) (fun q => (G q).obj (D.X i))) :
    (w.eval D r).Knots (w.eval D (r-1)) r (fun p => (F p).eval D) (fun q => (G q).eval D) where
  taut_f p := taut_eval (fun i => (h i).taut_f p)
  taut_g q := taut_eval (fun i => (h i).taut_g q)
  split n p x hx := by
    choose y z ny fy nz gz t using
      fun i => (h i).split _ p _ (node_eval_iff.mp hx i)
    refine ⟨D.pack T y,D.pack T z,by rw [node_eval_iff,get_pack]; exact ny,
      Sub.pack_mem.mpr fy, by rw [node_eval_iff,get_pack]; exact nz,
      Sub.pack_mem.mpr (fun i => ?_), thin_eval_iff.mpr (fun i => ?_)⟩
    · rw [show n+r = n-D.deg i+(r+D.deg i) by omega]
      exact gz i
    · simpa using t i
  disjoint n p y z ny fy nz gz t := by
    refine thin_eval_iff.mpr fun i => ?_
    refine (h i).disjoint _ p _ _ (node_eval_iff.mp ny i) (Sub.mem_eval.mp fy i)
      (node_eval_iff.mp nz i) ?_ ?_
    · rw [show n-D.deg i+(r+D.deg i) = n+r by omega]
      exact Sub.mem_eval.mp gz i
    · simpa using thin_eval_iff.mp t i

lemma exists_eval_bot (h : ∀ i, ∃ n, (w n).obj (D.X i) = ⊥) :
    ∃ r, w.eval D r = ⊥ := by
  choose n hn using h
  obtain ⟨r,hr⟩ := (Set.finite_range (fun i => n i - D.deg i)).bddBelow
  exact ⟨r, eval_bot fun i => le_bot_iff.mp ((w.mono (le_sub_iff_add_le.mp
    (hr (Set.mem_range_self i))) _).trans_eq (hn i))⟩

lemma exists_eval_top (h : ∀ i, ∃ n, (w n).obj (D.X i) = ⊤) :
    ∃ r, w.eval D r = ⊤ := by
  choose n hn using h
  obtain ⟨r,hr⟩ := (Set.finite_range (fun i => n i - D.deg i)).bddAbove
  exact ⟨r, eval_top fun i => top_le_iff.mp ((hn i).ge.trans
    (w.mono (sub_le_iff_le_add.mp (hr (Set.mem_range_self i))) _))⟩

end Weight

namespace Sub

lemma exists_eval_bot {F : ℤ → T.Sub} (hf : ∀ i, Antitone fun n => (F n).obj (D.X i))
    (h : ∀ i, ∃ n, (F n).obj (D.X i) = ⊥) :
    ∃ m, (F m).eval D = ⊥ := by
  choose n hn using h
  obtain ⟨m,hm⟩ := (Set.finite_range n).bddAbove
  exact ⟨m, eval_bot fun i => le_bot_iff.mp
    ((hf i (hm (Set.mem_range_self i))).trans_eq (hn i))⟩

lemma exists_eval_top {F : ℤ → T.Sub} (hf : ∀ i, Antitone fun n => (F n).obj (D.X i))
    (h : ∀ i, ∃ n, (F n).obj (D.X i) = ⊤) :
    ∃ m, (F m).eval D = ⊤ := by
  choose n hn using h
  obtain ⟨m,hm⟩ := (Set.finite_range n).bddBelow
  exact ⟨m, eval_top fun i => top_le_iff.mp ((hn i).ge.trans
    (hf i (hm (Set.mem_range_self i))))⟩

end Sub

/-- Filtration data on a theory for mixed Hodge complexes. -/
@[ext] structure MH (T : Theory C) [∀ X, Module ℂ (T.obj X)] [T.Linear ℂ] where
  W : T.Weight
  F : ℤ → T.Sub
  G : ℤ → T.Sub
  [linear_w : ∀ n, (W n).Linear ℂ]
  [linear_f : ∀ n, (F n).Linear ℂ]
  [linear_g : ∀ n, (G n).Linear ℂ]

namespace MH

attribute [instance] linear_w linear_f linear_g

variable [∀ X, Module ℂ (T.obj X)] [T.Linear ℂ]
  [∀ X, Module ℂ (U.obj X)] [U.Linear ℂ]
  [∀ X, Module ℂ (V.obj X)] [V.Linear ℂ]
  (M : T.MH) (N : U.MH) (O : V.MH)

@[instance_reducible] def obj (X : C) : (T.obj X).MH where
  W n := (M.W n).obj X
  F n := (M.F n).obj X
  G n := (M.G n).obj X

lemma obj_into {X Y : C} (f : X ⟶ Y) :
    (M.obj Y).Into (M.obj X) (T.pull f) where
  w n _ hx := (M.W n).pull_mem f hx
  f n _ hx := (M.F n).pull_mem f hx
  g n _ hx := (M.G n).pull_mem f hx

@[instance_reducible] def pre (H : C' ⥤ C) : (T.pre H).MH where
  W := M.W.pre H
  F n := (M.F n).pre H
  G n := (M.G n).pre H

lemma obj_pre (H : C' ⥤ C) (X) : (M.pre H).obj X = M.obj (H.obj X) := rfl

/-- Filtration data on the total complex. -/
@[instance_reducible] def eval (D : Dia C) : (D.eval T).MH where
  W := M.W.eval D
  F n := (M.F n).eval D
  G n := (M.G n).eval D

lemma eval_of (X : C) : M.eval (of X) = M.obj X := rfl

lemma eval_pre (H : C' ⥤ C) (D : Dia C') :
    (M.pre H).eval D = M.eval (D.map H) := rfl

lemma eval_w (D : Dia C) : (M.eval D).W = M.W.eval D := rfl
lemma eval_f (D : Dia C) (n) : (M.eval D).F n = (M.F n).eval D := rfl
lemma eval_g (D : Dia C) (n) : (M.eval D).G n = (M.G n).eval D := rfl

lemma eval_into (f : D ⟶ᵈ E) : (M.eval E).Into (M.eval D) (f.eval T) where
  w _ _ := M.W.eval_mem₀ f
  f n _ := (M.F n).eval_mem f
  g n _ := (M.G n).eval_mem f

theorem isMHC_eval (D : Dia C) (h : ∀ i, (M.obj (D.X i)).IsMHC) :
    (M.eval D).IsMHC where
  w_mono := M.W.eval_mono D
  f_anti _ _ e := Sub.eval_le fun i => (h i).f_anti e
  g_anti _ _ e := Sub.eval_le fun i => (h i).g_anti e
  w_bot := Weight.exists_eval_bot fun i => (h i).w_bot
  w_top := Weight.exists_eval_top fun i => (h i).w_top
  f_bot := Sub.exists_eval_bot (fun i => (h i).f_anti) (fun i => (h i).f_bot)
  f_top := Sub.exists_eval_top (fun i => (h i).f_anti) (fun i => (h i).f_top)
  g_bot := Sub.exists_eval_bot (fun i => (h i).g_anti) (fun i => (h i).g_bot)
  g_top := Sub.exists_eval_top (fun i => (h i).g_anti) (fun i => (h i).g_top)
  pure r := ((M.eval D).pure_iff_knots r).mpr
    (Weight.knots_eval M.F M.G fun i => (h i).knots _)

/-- Induced structure on cohomology. -/
@[instance_reducible] def ev (D : Dia C) : (D.ev T).MH :=
  (M.eval D).coh

lemma ev_of (X : C) : M.ev (of X) = (M.obj X).coh := rfl

lemma ev_pre (H : C' ⥤ C) (D : Dia C') :
    (M.pre H).ev D = M.ev (D.map H) := rfl

lemma ev_w (D : Dia C) : (M.ev D).W = M.W.ev D := rfl
lemma ev_f (D : Dia C) (n) : (M.ev D).F n = (M.F n).ev D := rfl
lemma ev_g (D : Dia C) (n) : (M.ev D).G n = (M.G n).ev D := rfl

lemma ev_into (f : D.Hom E k) : (M.ev E).Into (M.ev D) (f.ev T) where
  w _ _ := M.W.ev_mem f
  f n _ := (M.F n).ev_mem f
  g n _ := (M.G n).ev_mem f

lemma eval_map (α : T.Hom U) (D : Dia C)
    (h : ∀ i, (M.obj (D.X i)).Into (N.obj (D.X i)) (α.app (D.X i))) :
    (M.eval D).Into (N.eval D) (α.eval D) where
  w n _ := α.eval_weight (w := M.W) (v := N.W) (r := n) (m := n) D
    (fun i _ hx => (h i).w (n + D.deg i) hx) _
  f n _ := α.eval_sub (s := M.F n) (t := N.F n) D (fun i _ hx => (h i).f n hx) _
  g n _ := α.eval_sub (s := M.G n) (t := N.G n) D (fun i _ hx => (h i).g n hx) _

lemma ev_map (α : T.Hom U) (D : Dia C)
    (h : ∀ i, (M.obj (D.X i)).Into (N.obj (D.X i)) (α.app (D.X i))) :
    (M.ev D).Into (N.ev D) (α.ev D) :=
  DG.MH.Into.coh (M.eval_map N α D h)

@[instance_reducible] def swap : T.MH where
  W := M.W
  F := M.G
  G := M.F

lemma swap_obj (X : C) : M.swap.obj X = (M.obj X).swap := rfl
lemma swap_eval (D : Dia C) : M.swap.eval D = (M.eval D).swap := rfl
lemma swap_ev (D : Dia C) : M.swap.ev D = (M.ev D).swap := rfl

variable [ProdCat C]

lemma eval_product (p : T.Pair U V)
    (h : ∀ X, (M.obj X).Product (N.obj X) (O.obj X) (p.app X)) (D E : Dia C) :
    (M.eval D).Product (N.eval E) (O.eval (D.tensor E)) (p.eval D E) where
  w := p.eval_weight (w := M.W) (v := N.W) (a := O.W)
    (fun i j X => (h X).w i j) D E
  f i j := Pair.Respects.eval (s := M.F i) (t := N.F j) (u := O.F (i+j))
    (fun X => (h X).f i j) D E
  g i j := Pair.Respects.eval (s := M.G i) (t := N.G j) (u := O.G (i+j))
    (fun X => (h X).g i j) D E

lemma ev_product (p : T.Pair U V)
    (h : ∀ X, (M.obj X).Product (N.obj X) (O.obj X) (p.app X)) (D E : Dia C) :
    (M.ev D).Product (N.ev E) (O.ev (D.tensor E)) (p.ev D E) :=
  DG.MH.Product.coh (M.eval_product N O p h D E)

end MH
end Theory
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
