module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Script

/-! ## Trees -/

/-! Binary splitting to linear depth by jointly tame families.
Implementation via `SingleStep` in analogy with `Log.Rail`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Context.Covers.Tree

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

def sprig : ℕ → Log.Shape
| 0 => .of Unit
| n+1 => .of (sprig n × Bool)

lemma card_sprig (n : ℕ) : Fintype.card (sprig n) = 2^n := by
  induction n with
  | zero => exact Fintype.card_unit
  | succ n ih =>
    change Fintype.card (sprig n × Bool) = _
    simp [ih,pow_succ]

variable {I P : Type}
variable (N : I → ℕ)

structure Node where
  i : I
  n : ℕ
  high : n ≤ N i
  spr : sprig n

abbrev Leaf := Σ i, sprig (N i)
abbrev Fork := {v : Node N // v.n < N v.i}

abbrev top (i : I) : Node N := ⟨i,0,Nat.zero_le _,()⟩
abbrev tip (l : Leaf N) : Node N := ⟨l.1,_,le_refl _,l.2⟩
abbrev par (f : Fork N) : Node N := f.val
abbrev bud (c : Bool) (f : Fork N) : Node N := ⟨_,f.val.n+1,f.prop,(f.val.spr,c)⟩

private lemma conservation {A : I → Type*} [∀ i, AddCommMonoid (A i)]
    (h : ∀ v : Node N, A v.i)
    (hh : ∀ f, h (bud N true f) + h (bud N false f) = h (par N f))
    (i : I) : ∑ r, h (tip N ⟨i,r⟩) = h (top N i) := by
  suffices ∀ n (l : n ≤ N i), ∑ r, h ⟨i,n,l,r⟩ = h (top N i) from this _ le_rfl
  intro n
  induction n with
  | zero =>
    intro l
    change (∑ r : Unit, (h ⟨i,0,l,r⟩ : A i) : A i) = _
    rw [Fintype.sum_unique]
  | succ n ih =>
    intro l
    have l' := Nat.le_of_succ_le l
    change (∑ r : sprig n × Bool, (h ⟨i,n+1,l,r⟩ : A i) : A i) = _
    rw [Fintype.sum_prod_type, ← ih l']
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]
    exact hh ⟨⟨i,n,l',r⟩,l⟩

abbrev run {J : Type} (f : J → I) (p : J × P) := (f p.1,p.2)

variable {b : Budget (I × P)} {R : Type*} [Ring R] {L : Plot R} {S : I × P → Subring R}

abbrev Link := Bool × (Fork N × P)
abbrev src (e : Link (P := P) N) := run (par N) e.2
abbrev dst (e : Link (P := P) N) := run (bud N e.1) e.2

abbrev base := run (P := P) (Node.i (N := N))

lemma tree_step (d : Poly b.v (fun w => N w.1)) :
    SingleStep (b.comp (base N)) (run (top N)) (src N) (dst N) where
  cover := by
    rintro ⟨⟨i,_|n,l,r⟩,p⟩
    · exact .inl ⟨(i,p),rfl⟩
    · exact .inr ⟨(r.2,⟨⟨i,n,Nat.le_of_succ_le l,r.1⟩,l⟩,p),rfl⟩
  separate := fun _ _ h =>
    Nat.succ_ne_zero _ (congrArg (fun v => v.1.n) h)
  inj := by
    rintro ⟨c,⟨⟨i,n,_,r⟩,_⟩,p⟩ ⟨c',⟨⟨i',n',_,r'⟩,_⟩,p'⟩ h
    cases h
    rfl
  rel _ := le_rfl
  scale _ := rfl
  depth := by
    refine ⟨fun v => v.1.n,(d.comp (base N)).of_le' (fun v => ?_),fun _ => Nat.lt_succ_self _⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr v.1.high

open VP

def glue {J : Type} {b : Budget (Bool × J)} {S} {X Y : VP L b S}
    (f : ∀ c, (reindex (Prod.mk c)).obj X ⟶ (reindex (Prod.mk c)).obj Y) : X ⟶ Y where
  raw w := (f w.1).raw w.2
  over w := (f w.1).over w.2
  good := by
    intro p q hp hq
    have ok c := (f c).good (X.license_pull hp (Prod.mk c) .rfl)
      (Y.license_pull hq (Prod.mk c) .rfl)
    refine Plot.Good.cover₂ (Prod.mk false) (Prod.mk true) ?_ (ok false) (ok true)
    rintro ⟨_|_,j⟩
    · exact .inl ⟨j,rfl⟩
    · exact .inr ⟨j,rfl⟩

variable {N} {X : VP L b S} {Y : VP L (b.comp (base N)) (S ∘ base N)}
variable (f : ∀ c, (reindex (run (par N))).obj Y ⟶ (reindex (run (bud N c))).obj Y)
variable (g : X ⟶ (reindex (run (top N))).obj Y)

private def grow (i : I) (p : P) : ∀ n l r, X.raw (i,p) ⟶ Y.raw (⟨i,n,l,r⟩,p)
| 0,_,_ => g.raw (i,p)
| n+1,l,r =>
  let l' := Nat.le_of_succ_le l
  grow i p n l' r.1 ≫ (f r.2).raw (⟨⟨i,n,l',r.1⟩,l⟩,p)

lemma tree_grow (d : Poly b.v (fun w => N w.1)) :
    ∃ h : (reindex (base N)).obj X ⟶ Y,
      (reindex (run (top N))).map h = g ∧
      ∀ c, (reindex (run (bud N c))).map h = (reindex (run (par N))).map h ≫ f c := by
  let t (v : Node N × P) : X.raw (base N v) ⟶ Y.raw v :=
    grow f g v.1.i v.2 v.1.n v.1.high v.1.spr
  let k : (reindex (src N)).obj Y ⟶ (reindex (dst N)).obj Y := glue f
  have a (w) : t (run (top N) w) = g.raw w := by unfold t run top; rw [grow]
  have e (z) : t (dst N z) = t (src N z) ≫ k.raw z := by
    unfold t dst run bud
    rw [grow]
    rfl
  refine ⟨(tree_step N d).arrow (fun _ => le_rfl) g 0 (𝟙 _) k t a (fun z => ?_),
    Hom.ext a, fun c => Hom.ext (fun v => e (c,v))⟩
  rw [e, Hom.raw_zero, Hom.raw_id, zero_add, Category.id_comp]

variable (a : Y ⟶ (reindex (base N)).obj X)

def plusEq {A : Type*} [Add A] (x y z : A) := x + y = z

lemma tree_total (d : Poly b.v (fun w => N w.1))
    (hg : g ≫ (reindex (run (top N))).map a = 𝟙 _)
    (hf : plusEq (f true ≫ (reindex (run (bud N true))).map a)
          (f false ≫ (reindex (run (bud N false))).map a)
          ((reindex (run (par N))).map a)) :
    ∃ h : (reindex (base N)).obj X ⟶ Y, ∀ i p,
      ∑ r, (h ≫ a).raw (tip N ⟨i,r⟩,p) = 𝟙 (X.raw (i,p)) := by
  obtain ⟨h,ht,hb⟩ := tree_grow f g d
  have top_eq : (reindex (run (top N))).map (h ≫ a) = 𝟙 _ := by
    rw [Functor.map_comp,ht]
    exact hg
  have plus : plusEq ((reindex (run (bud N true))).map (h ≫ a))
      ((reindex (run (bud N false))).map (h ≫ a))
      ((reindex (run (par N))).map (h ≫ a)) := by
    unfold plusEq at *
    rw [Functor.map_comp,Functor.map_comp,Functor.map_comp,hb,hb]
    erw [Category.assoc,Category.assoc,← Preadditive.comp_add,hf]
  refine ⟨h, fun i p =>
    (conservation N (A := fun i => X.raw (i,p) ⟶ X.raw (i,p))
      (fun v => (h ≫ a).raw (v,p))
      (fun v => congrArg (fun e => Hom.raw e (v,p)) plus) i).trans
      (congrArg (fun e => Hom.raw e (i,p)) top_eq)⟩

end BSD.P4.Context.Covers.Tree
end

/-! ## Garden -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Script

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tree

abbrev soil (N : I → ℕ) := Node.i (N := N)

/-- A tree of tokens to linear depth. Each fork splits by a disjoint square. -/
structure Garden (x : h.Script u) (d : NT u s) (N : I → ℕ) where
  n : NT (u ∘ soil N) s
  roomy : (x.pull (soil N)).Roomy n
  le : n ≤ reNT (soil N) d
  top_eq : reNT (Tree.top N) n = d
  fork : ∃ e, ((x.pull (soil N)).pull (par N)).Square e
    (reNT (bud N true) n) (reNT (bud N false) n) (reNT (par N) n)

namespace Garden

variable {x : h.Script u} {d} {N : I → ℕ} (y : Garden x d N) (z : x.Roomy d)

abbrev token := y.roomy.token

abbrev flow := z.token.stream (soil N) y.token y.le

abbrev over {J : Type} (r : J → Node N) :=
  (h.reel _ r).map (y.flow z)

lemma top_iso : IsIso (y.over z (Tree.top N)) := by
  rw [over,flow,z.token.pull_stream]
  have := z.token.stream_iso (soil N ∘ Tree.top N) (y.token.pullOnly (Tree.top N))
    ((reNT (Tree.top N)).monotone y.le) y.top_eq
  exact @IsIso.comp_isIso _ _ _ _ _ (y.token.cmpOnly (Tree.top N)).hom _ _ this

section

variable {P : Type*} [Category* P] [Preadditive P]
variable {X X' Y Y' Z Z' W : P}

private lemma conjugate (i : X ≅ X') (j : Y ≅ Y') (k : Z ≅ Z')
    (a : X ⟶ W) (b : Y ⟶ W) (c : Z ⟶ W) (A : X' ⟶ W) (B : Y' ⟶ W) (C : Z' ⟶ W)
    (ha : a = i.hom ≫ A) (hb : b = j.hom ≫ B) (hc : c = k.hom ≫ C)
    (f : X' ⟶ Y') (g : X' ⟶ Z') (r : Y' ⟶ X') (s : Z' ⟶ X')
    (e : f ≫ r + g ≫ s = 𝟙 _) (hr : r ≫ A = B) (hs : s ≫ A = C) :
    ∃ (f : X ⟶ Y) (g : X ⟶ Z), plusEq (f ≫ b) (g ≫ c) a := by
  have : f ≫ B + g ≫ C = A := by
    rw [← hr,← hs,← Category.assoc,← Category.assoc,← Preadditive.add_comp,e,Category.id_comp]
  refine ⟨i.hom ≫ f ≫ j.inv, i.hom ≫ g ≫ k.inv, ?_⟩
  simp [plusEq,ha,hb,hc,← Preadditive.comp_add,this]

end

abbrev atNode {J : Type} (r : J → Node N) :=
  (h.reel _ r).obj y.token.obj

lemma split :
    ∃ (f : y.atNode (par N) ⟶ y.atNode (bud N true))
      (g : y.atNode (par N) ⟶ y.atNode (bud N false)),
      plusEq (f ≫ y.over z (bud N true)) (g ≫ y.over z (bud N false)) (y.over z (par N)) := by
  obtain ⟨_,k⟩ := y.fork
  obtain ⟨f,g,e⟩ := k.admits
  let cmp q := y.token.cmpOnly (J := Fork N) q
  have eq q := z.token.pull_stream (soil N) y.token y.le (K := Fork N) q
  let fromFork := soil N ∘ par N
  exact conjugate (cmp (par N)) (cmp (bud N true)) (cmp (bud N false))
    _ _ _ _ _ _ (eq (par N)) (eq (bud N true)) (eq (bud N false)) f g
    (k.rb.token.inc k.rd.token k.bd) (k.rc.token.inc k.rd.token k.cd) e
    (z.token.inc_stream fromFork k.rd.token ((reNT (par N)).monotone y.le) k.rb.token k.bd)
    (z.token.inc_stream fromFork k.rd.token ((reNT (par N)).monotone y.le) k.rc.token k.cd)

variable (small : Lin u (fun i => N i))

include small in
lemma total :
    ∃ f : (h.reel u (soil N)).obj z.token.obj ⟶ y.token.obj,
      ∀ i p, ∑ r, (f ≫ y.flow z).raw (tip N ⟨i,r⟩,p) = 𝟙 (z.token.obj.raw (i,p)) := by
  obtain ⟨f,g,e⟩ := y.split z
  have s : Poly (h.wx u).b.v (fun w => N w.1) := (small.comp Prod.fst).poly
  have := y.top_iso z
  let branch (c : Bool) : y.atNode (par N) ⟶ y.atNode (bud N c) := by
    cases c
    · exact g
    · exact f
  let a := y.over z (Tree.top N)
  let b := inv (y.over z (Tree.top N))
  have eq : b ≫ a = 𝟙 _ := IsIso.inv_hom_id (y.over z (Tree.top N))
  exact tree_total (X := z.token.obj) (Y := y.token.obj) (N := N)
    branch b (y.flow z) s eq e

abbrev stem (N : I → ℕ) : Leaf N → I := Sigma.fst

abbrev tipTwist := reNT (tip N) y.n

lemma more : (x.pull (stem N)).Roomy y.tipTwist := y.roomy.pull (tip N)

lemma less : y.tipTwist ≤ reNT (stem N) d := (reNT (tip N)).monotone y.le

include small in
lemma harvest :
    ∃ f : (h.reel u (stem N)).obj z.token.obj ⟶ y.more.token.obj, ∀ i p,
      ∑ r, (f ≫ z.token.stream (stem N) y.more.token y.less).raw (⟨i,r⟩,p) =
        𝟙 (z.token.obj.raw (i,p)) := by
  obtain ⟨g,b⟩ := y.total z small
  let F := h.reel (u ∘ soil N) (tip N)
  let f : (h.reel u (stem N)).obj z.token.obj ⟶ y.more.token.obj :=
    F.map g ≫ (y.token.cmpOnly (tip N)).hom
  have e : F.map (g ≫ y.flow z) = f ≫ z.token.stream (stem N) y.more.token y.less := by
    rw [Functor.map_comp]
    exact ((F.map g) ≫= z.token.pull_stream (soil N) y.token y.le (tip N)).trans
      (Category.assoc ..).symm
  refine ⟨f, fun i p => ?_⟩
  rw [← e]
  exact b i p

include small

lemma count : ExpLin u (fun i => Fintype.card (sprig (N i))) := by
  refine (small.mul_const (Real.log 2)).exp.congr fun i => ?_
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num),card_sprig,Nat.cast_pow,Nat.cast_ofNat]

lemma done (M : Memo h) (test : M.Done y.more.token) : M.Done z.token := by
  obtain ⟨f,b⟩ := y.harvest z small
  let k := z.token.pullOnly (stem N)
  let e := z.token.cmpOnly (stem N)
  let g := y.more.token.inc k y.less
  refine M.batch z.token _ (count small)
    (M.forward (.inc y.more.token k y.less) test (e.inv ≫ f)) (fun i p => ?_)
  change 𝟙 (z.token.obj.raw (i,p)) = ∑ r, (e.hom ≫ ((e.inv ≫ f) ≫ g) ≫ e.inv).raw (⟨i,r⟩,p)
  rw [show e.hom ≫ ((e.inv ≫ f) ≫ g) ≫ e.inv = f ≫ g ≫ e.inv by
    simp only [Category.assoc,Iso.hom_inv_id_assoc]]
  exact (b i p).symm

end Garden
end Script

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
