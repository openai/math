module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Generator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.ZMT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Locus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Fiber

/-!
Extending a stalk functional over a finite test.

For a generating chart, we assign locally constant labels upstairs
after a pointed finite extension with base irreducible. The graph spanned
by the generator and those labels is then single-valued: vertical
membership persists up to the generic point, where all generator values
are labeled according to the given functional.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

set_option autoImplicit false

@[expose] public noncomputable section

namespace BSD.Moon

open Land Plate

variable {X U W Y : Land} {T : Type} [AddCommGroup T]

namespace Box

section

variable {i : U ⟶ W} {k : W ⟶ X}

/-- Comparing a point of the chart to a point of the finite
compactification: agreement is a clopen. -/
private theorem local_agreement (hi : Op i) (hk : SepMap k) (h : Et (i ≫ k))
    (a : Y ⟶ U) (b : Y ⟶ W) (e : a ≫ i ≫ k = b ≫ k) (y : Y.Pt) :
    ∃ (Z : Land) (g : Z ⟶ Y) (z : Z.Pt), Et g ∧ g z = y ∧
      ∀ t, i (a (g t)) = b (g t) ↔ i (a y) = b y := by
  by_cases m : i (a y) = b y
  · obtain ⟨_,c,d,p,hd,sq,n,rfl⟩ := hi.et.common b m
    have : c ≫ i ≫ k = (d ≫ a) ≫ i ≫ k :=
      (congrArg (· ≫ k) sq).trans (congrArg (d ≫ ·) e.symm)
    obtain ⟨_,g,z,hg,r,rfl⟩ := h.equal this n
    have r' : (g ≫ d) ≫ a ≫ i = (g ≫ d) ≫ b :=
      (congrArg (· ≫ i) r.symm).trans (congrArg (g ≫ ·) sq)
    exact ⟨_,_,z,hg.comp hd,rfl,fun t => iff_of_true (congrArg (fun j => j t) r') m⟩
  · obtain ⟨_,d,hd,_,r⟩ := hk.equalizer (show (a ≫ i) ≫ k = b ≫ k from e)
    obtain ⟨_,g,hg,s⟩ := hd.complement
    rw [r] at s
    obtain ⟨z,rfl⟩ := (Set.ext_iff.mp s y).mpr m
    exact ⟨_,_,z,hg.et,rfl,fun t => iff_of_false ((Set.ext_iff.mp s _).mp ⟨t,rfl⟩) m⟩

open Classical in
private theorem label_term (hi : Op i) (hk : SepMap k) (h : Et (i ≫ k))
    (a : Y ⟶ U) (b : Y ⟶ W) (e : a ≫ i ≫ k = b ≫ k) (t : T) :
    (constant Y T).Gl (𝟙 _) (fun y => if i (a y) = b y then t else 0) := by
  refine descent _ _ ⟨fun _ g P step y => ?_⟩
  obtain ⟨_,d,z,hd,rfl,r⟩ := local_agreement hi hk h
    (g ≫ a) (g ≫ b) (congrArg (g ≫ ·) e) y
  exact step d hd ((constant.gl _ (if i (a (g (d z))) = b (g (d z)) then t else 0)).congr
    (fun p => if_congr (r p).symm rfl rfl)) z

private theorem branches (hk : FinMap k) (x : X.Pt) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), FinMap f ∧ Generic y ∧ f y = x ∧
      ∀ w, k w = x → ∃ d : Y ⟶ W, d ≫ k = f ∧ d y = w := by
  have s := hk.fiber_finite x
  obtain ⟨_,f,y,-,hf,rfl,r⟩ := hk.ft.simultaneous (𝟙 _) x s.toFinset
    (fun _ m => s.mem_toFinset.mp m)
  obtain ⟨_,g,z,-,hg,t,rfl⟩ := y.envelope
  refine ⟨_,_,z,hg.finMap.comp (hf hk),t,rfl,fun w m => ?_⟩
  obtain ⟨d,e,n⟩ := r w (s.mem_toFinset.mpr m)
  exact ⟨g ≫ d,congrArg (g ≫ ·) e,n⟩

end

variable {j : U ⟶ X}

/-- **Labeling** the geometric fiber of a chart by a locally
constant function after finite base change, pointed above x. -/
theorem chart_labels (h : Et j) (s : SepMap j) (x : X.Pt) (l : {u // j u = x} → T) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), FinMap f ∧ Generic y ∧ f y = x ∧
      ∃ (P : Land) (a : P ⟶ U) (b : P ⟶ Y), PB a b j f ∧
        ∃ t : (constant P T).sec, ∀ p, b p = y → ∀ e, t p = l ⟨a p,e⟩ := by
  classical
  obtain ⟨_,i,k,hi,hk,rfl⟩ := open_finite s h.ft h.lqf
  obtain ⟨Y,f,y,hf,g,rfl,r⟩ := branches hk x
  obtain ⟨P,a,b,sq⟩ := h.ft.pb f
  refine ⟨_,_,y,hf,g,rfl,_,_,_,sq,?_⟩
  let L := {u // (i ≫ k) u = f y}
  let : Fintype L := (h.fiber_finite (f y)).fintype
  choose d dk dy using fun u : L => r (i u) u.2
  let t (u : L) : (constant P T).sec := ⟨_,label_term hi hk.sepMap h a (b ≫ d u)
    (sq.w.trans (congrArg (b ≫ ·) (dk u).symm)) (l u)⟩
  refine ⟨∑ u, t u,fun p m e => ?_⟩
  have val (u : L) : t u p = if i (a p) = i u then l u else (0 : T) :=
    if_congr (by rw [comp_apply,m,dy]) rfl rfl
  rw [sec.sum_apply,Finset.sum_eq_single_of_mem ⟨a p,e⟩ (Finset.mem_univ _)]
  · exact (val _).trans (_root_.ite_eq_left rfl)
  · exact fun u _ n => (val _).trans (_root_.ite_eq_right fun e => n (Subtype.ext (hi.injective e).symm))

section Graph

variable {A : Box X} {x : X.Pt}

/-- A multivalued subsheaf with constant target which is
single-valued generically is the graph of a map. -/
private theorem graph (g : Generic x) (S : (A.prod (constant X T)).Sub)
    (onto : ∀ y a, ∃ t, (a,t) ∈ S y) (l : A.stalk x →+ T)
    (at_gen : ∀ a t, (a,t) ∈ S x → l a = t) :
    ∃ u : A.raw (constant X T), u.Closed 0 ∧ ∀ a, u x a = l a := by
  have vert (y : X.Pt) (t : T) (m : (0,t) ∈ S y) : t = 0 := by
    have c : (A.prod (constant X T)).Gl (𝟙 X) (fun _ => (0,t)) :=
      ⟨A.gl_zero _,constant.gl _ _⟩
    exact (at_gen _ _ ((S.locus c x).mp (g.mem_open _ ((S.locus c y).mpr m)))).symm.trans
      (map_zero _)
  let p := (prod.fst _ _).comp S.ι
  have b : p.Bij := by
    intro y
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,fun a => ?_⟩
    · rintro ⟨⟨a,t⟩,m⟩ (e : a = 0)
      subst a; obtain rfl := vert y t m; rfl
    · obtain ⟨t,m⟩ := onto y a
      exact ⟨⟨_,m⟩,rfl⟩
  obtain ⟨q,c,e,-⟩ := b.exists_inv_closed ((prod.closed_fst _ _).comp_left S.closed_ι)
  refine ⟨_,(prod.closed_snd _ _).comp_left (S.closed_ι.comp_left c),fun a => ?_⟩
  have r : (q x a).1.1 = a := DFunLike.congr_fun (raw.ext_iff.mp e x) a
  exact (at_gen _ _ (q x a).2).symm.trans (congrArg l r)

/-- A stalk functional comes from a map to the constant box if it
labels the generator locally constantly at all lifts of the generic
point. -/
theorem Spans.extend (g : Generic x) (hj : Et j) (a : A.RawSingle 0)
    {s : (pull j A).sec} (h : Spans j s) (t : (constant U T).sec)
    (l : A.stalk x →+ T)
    (match_ : ∀ u (e : j u = x), l (A.castStalk e (s u)) = t u) :
    ∃ v : A.raw (constant X T), v.Closed 0 ∧ ∀ b, v x b = l b := by
  let B := A.prod (constant X T)
  have b : B.RawSingle 0 := a.prod (constant_rawSingle X T)
  let r : (pull j B).sec := ⟨fun u => (s u,t u),s.gl,t.gl⟩
  have p : PureValues j r := fun _ => ⟨0,b _ _⟩
  let S := (p.span hj).rearm (fun y c _ => by
    rw [b.zeroD y c]; exact DG.Sub.zero_mem _)
  refine graph g S ?_ l ?_
  · let u := (prod.fst _ _).comp S.ι
    intro y c
    obtain ⟨⟨⟨_,z⟩,m⟩,rfl⟩ := Spans.iff.mp h
      (fun y => (u y).val.range) (fun w => ⟨⟨_,p.mem hj w⟩,rfl⟩) y c
    exact ⟨z,m⟩
  · intro c z m
    refine AddSubgroup.mem_closure.mp (show (_,_) ∈ AddSpan j r x from m) l.graph ?_
    rintro _ ⟨⟨u,rfl⟩,rfl⟩
    exact match_ u rfl

end Graph

variable {A : Box X} {f : Y ⟶ X} {s : (pull j A).sec}

/-- Generators are preserved by base change. -/
theorem Spans.base_change (h : Spans j s) {P : Land} {a : P ⟶ U} {b : P ⟶ Y}
    (sq : PB a b j f) :
    ∃ t : (pull b (pull f A)).sec,
      Spans b t ∧ ∀ p, t p = A.castStalk (sq.apply p) (s (a p)) := by
  refine ⟨⟨_,(s.glPull.res a).rebase sq.w⟩, iff.mpr ?_,fun _ => rfl⟩
  intro S m y
  refine h.subgroup (f y) (S y) (fun u e => ?_)
  obtain ⟨p,rfl,rfl⟩ := sq.exists_pt u y e
  exact m p

/-- **Virtual extension** to a finite pointed test. -/
theorem Noeth.virtual (n : Noeth A) (a : A.RawSingle 0) {x : X.Pt}
    (l : A.stalk x →+ T) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt) (e : f y = x), FinMap f ∧
      ∃ v : (pull f A).raw (constant Y T),
        v.Closed 0 ∧ ∀ b, v y b = l (A.castStalk e b) := by
  obtain ⟨_,j,hj,sj,s,-,h⟩ := n.generator
  obtain ⟨_,f,y,hf,g,rfl,_,i,k,sq,t,m⟩ := chart_labels hj sj x
    (fun u => l (A.castStalk u.2 (s u)))
  obtain ⟨r,d,h⟩ := h.base_change sq
  refine ⟨_,_,y,rfl,hf,d.extend g (hj.bc sq) (fun _ => a _) t l ?_⟩
  rintro p rfl
  rw [h]
  exact (m p rfl (sq.apply p)).symm

end Box
end BSD.Moon

end
end OAI.NumberTheory.BirchSwinnertonDyer
