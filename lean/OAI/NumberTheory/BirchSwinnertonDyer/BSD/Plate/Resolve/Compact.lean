module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Embedded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {X U : Sch k} {A B : Stage k} {c : ℕ}

abbrev blank (X : Sch k) [Nice X] (h : 0 < c) : Stage k :=
  ⟨X,‹_›,c,h,fun _ => ⊤,fun _ => .top,rfl,fun _ _ => rfl,fun _ _ ht ⟨i,hi⟩ => (ht i hi |>.2 rfl).elim⟩

lemma Track.complete (t : Track A B) (h : IsProper A.X.scheme.hom) :
    IsProper B.X.scheme.hom := by
  have := t.proper
  rw [← Over.w t.p.scheme]
  infer_instance

private lemma middle [Nice U] [CharZero k] (u : U ⟶ A.X)
    [h : IsImmersion u.scheme.left] [IsProper A.X.scheme.hom] :
    ∃ (X : Sch k) (_ : Nice X) (_ : IsProper X.scheme.hom)
      (v : U ⟶ X) (p : X ⟶ A.X), Op v ∧ v ≫ p = u := by
  obtain ⟨_,a,b,ha,hb,e⟩ := IsImmersion.isImmersion_iff_exists_of_quasiCompact.mp h
  obtain ⟨Y,j,i,hj,hi,rfl⟩ := u.factor_of_scheme a b ha hb e
  obtain ⟨I,d⟩ := exists_defines i
  have clean (x) : Clean k (I.st (im (j ≫ i) x)) := by
    rw [im_comp,← d.ker rfl]
    apply (clean_ker_iff (d.surj rfl)).mpr
    exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (sm j (q:=x) rfl) (sm_open _ _)).symm
  obtain ⟨B,t,K,r,n⟩ := repair A I
  obtain ⟨X,_,p,q⟩ := Nice.cut n
  have := q.closed
  have := t.complete ‹_›
  obtain ⟨w,b⟩ := t.away (fun x => r.off _ (clean x))
  have e : w ≫ t.p = j ≫ i := b.w
  obtain ⟨v,rfl⟩ := (q.factor w).mpr (by
    have g : K.pull w = (I.pull t.p).pull w := Idl.ext fun x => by
      rw [Idl.st_pull _ _ rfl, Idl.st_pull _ w rfl, r.exact]
      rw [← im_comp,e]
      exact clean _
    rw [g,← Idl.pull_comp,e,Idl.pull_comp,d.zero,Idl.pull_bot])
  obtain ⟨s,y⟩ := (d.factor (p ≫ t.p)).mpr (bot_unique ((Idl.pull_mono r.sub p).trans q.zero.le))
  have := d.mono
  refine ⟨X,‹_›,by rw [← Over.w p.scheme]; infer_instance, v,p ≫ t.p,?_,e⟩
  apply op_pb (q:=𝟙 U) (u:=s) (v:=j)
  refine ⟨(cancel_mono i).mp (by rw [Category.id_comp,Category.assoc,y]; exact e),fun _ g => g,?_⟩
  intro S _ f x z h
  obtain ⟨l,g,g'⟩ := b.lift (p.app f x) z (by
    change (p ≫ t.p).app _ _ = _
    rw [← y,Sch.comp_app,h]
    rfl)
  exact ⟨l,q.inj g,g'⟩

open Scheme.IdealSheafData in
lemma vanishes {s : Set X.scheme.left} (h : IsClosed s) :
    ∃ I : Idl X, I.V = s := by
  -- Bring a closed subscheme to Sch, as in `Common.Sch.closed_sub_of_scheme`
  let i := (vanishingIdeal ⟨s,h⟩).subschemeι
  let T := Over.mk (i ≫ X.scheme.hom)
  let Y := (Sch.toOver k).objPreimage T
  let e : Y.scheme ≅ T := (Sch.toOver k).objObjPreimageIso T
  let j : Y ⟶ X := (Sch.toOver k).preimage (e.hom ≫ Over.homMk i rfl)
  let f : Y.scheme.left ⟶ (vanishingIdeal ⟨s,h⟩).subscheme := e.hom.left
  have : IsIso f := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have g : j.scheme.left = f ≫ i :=
    congrArg Over.Hom.left ((Sch.toOver k).map_preimage _)
  have : IsClosedImmersion j.scheme.left := by rw [g]; infer_instance
  obtain ⟨I,d⟩ := exists_defines j
  refine ⟨I,d.V.trans ?_⟩
  change Set.range j.scheme.left = s
  rw [g]
  exact (f.surjective.range_comp i).trans (range_subschemeι _)

/-- Infinity is given exactly by the walls with index from `c` onwards. -/
structure Border (A : Stage k) (c : ℕ) (u : U ⟶ A.X) : Prop where
  op : Op u
  proj : IsProper A.X.scheme.hom
  age : c ≤ A.age
  mem (x : A.Pt) : x ∈ Set.range (im u) ↔ ∀ i, c ≤ i → x ∉ (A.W i).V

lemma Track.exterior (t : Track A B) {v : U ⟶ B.X} {u : U ⟶ A.X}
    (e : v ≫ t.p = u) (h : ∀ x, im v x ∉ t.E.V) (i) :
    (B.W i).pull v = (A.W i).pull u :=
  Idl.ext fun x => by
    rw [← e, Idl.pull_comp, Idl.st_pull _ _ rfl, Idl.st_pull _ v rfl, t.wall (h x)]

lemma border [CharZero k] [Nice X] [Nice U] (u : U ⟶ X) [IsImmersion u.scheme.left]
    [IsProper X.scheme.hom] (pos : 0 < c) :
    ∃ (B : Stage k) (v : U ⟶ B.X) (p : B.X ⟶ X), Border B c v ∧ v ≫ p = u ∧
      (∀ i, (B.W i).pull v = ⊤) ∧
      ∃ d : Cut B.X, ∀ x, x ∈ Set.range (im v) ↔ x ∉ (sign d.s).V := by
  obtain ⟨Y,_,_,j,q,hj,e⟩ := middle (A:=blank X pos) u
  let A := blank Y pos
  obtain ⟨I,g⟩ := vanishes (X:=A.X) (s:=(Set.range (im j))ᶜ)
    j.scheme.left.isOpenEmbedding.isOpen_range.isClosed_compl
  obtain ⟨B,t,s,r⟩ := principalize_one A I
  rw [g] at s
  obtain ⟨v,pb⟩ := t.away (v:=j) (fun x m => s m (Set.mem_range_self x))
  have mem (y) : y ∈ Set.range (im v) ↔ y ∉ t.E.V := by
    rw [mem_pb pb, ← r,Idl.mem_pull,g,Set.notMem_compl_iff]
  obtain ⟨d,a⟩ := t.cartier.exists_cut
  have comm : v ≫ t.p = j := pb.w
  exact ⟨B,v,t.p ≫ q, ⟨op_pb pb,t.complete ‹_›,t.age,fun y => (mem y).trans (t.E_iff y)⟩,
    by rw [← Category.assoc,comm,e],
    t.exterior comm (fun x => (mem _).mp (Set.mem_range_self x)),
    d,fun y => by rw [a,mem]⟩

variable {u : U ⟶ A.X}

lemma Border.lift (b : Border A c u) (t : Track A B)
    (h : ∀ x, im u x ∉ t.trace) :
    ∃ v, Border B c v ∧ v ≫ t.p = u ∧
      (∀ i, (B.W i).pull v = (A.W i).pull u) ∧ t.E.pull v = 1 := by
  have := b.op
  obtain ⟨v,p⟩ := t.away h
  have e : v ≫ t.p = u := p.w
  have g (x) : im v x ∉ t.E.V := t.off <| by rw [← im_comp,e]; exact h x
  refine ⟨v,⟨op_pb p,t.complete b.proj,b.age.trans t.age,fun y => ?_⟩,e,t.exterior e g,
    by rw [Idl.one_eq,Idl.unit]; exact g⟩
  by_cases a : y ∉ t.E.V
  · rw [mem_pb p,b.mem]
    exact forall₂_congr fun i _ => by rw [← Idl.mem_pull,Idl.not_mem,t.wall a,Idl.not_mem]
  · exact iff_of_false (by rintro ⟨x,rfl⟩; exact a (g x))
      fun m => a ((t.E_iff _).mpr fun i l => m i (b.age.trans l))

lemma Border.insert [CharZero k] (b : Border A c u) {i : ℕ} (hi : 0 < i) (ic : i < c)
    {H : Idl A.X} (l : H.LP) (g : ∀ x, im u x ∈ A.good H ∅) :
    ∃ (D : Stage k) (v : U ⟶ D.X) (p : D.X ⟶ A.X), Border D c v ∧ v ≫ p = u ∧
      (D.W i).pull v = H.pull u ∧
      ∀ j, j ≠ i → (D.W j).pull v = (A.W j).pull u := by
  obtain ⟨B,t,s,a⟩ := strong l
  obtain ⟨v,d,e,w,f⟩ := b.lift t (fun x => s.off _ (g x))
  let W := fun j => if j = i then t.act 1 H else B.W j
  have ax (y) : Axes k ⊥ (fun j => (W j).st y) Set.univ := by
    apply Axes.transfer (a y) (fun j k => j = if k = 0 then i else k)
    · intro j _ n
      rcases eq_or_ne j i with rfl|z
      · exact ⟨0,by simp,by simp [W,Stage.overlay],by simp⟩
      have p : j ≠ 0 := by rintro rfl; exact n (by simp [W,z,B.zero])
      exact ⟨j,by simp,by simp [W,z,Stage.overlay,p],by simp [p]⟩
    · exact fun _ _ _ m n => m.trans n.symm
  let D : Stage k := {B with
    W := W
    axes := ax
    lp := fun j => by unfold W; split; exact s.legal.lp l; exact B.lp _
    zero := by simp [W,hi.ne,B.zero]
    pad := fun j h => by simp [W,(ic.trans_le (d.age.trans h)).ne',B.pad j h]}
  have r (j) (h : j ≠ i) : D.W j = B.W j := _root_.ite_eq_right h
  refine ⟨D,v,t.p,⟨d.op,d.proj,d.age,fun y => (d.mem _).trans (forall₂_congr fun j h => by
    rw [r j (ic.trans_le h).ne'])⟩,e,?_,fun j n => by rw [r j n]; exact w j⟩
  rw [show D.W i = t.act 1 H from _root_.ite_eq_left rfl, ← e,Idl.pull_comp,s.legal.exact,
    pow_one,Idl.pull_mul,f,mul_one]

lemma good_op [Nice U] [Op u] {H : Idl A.X} {x}
    (h : Axes k ⊥ (fun i => ((A.overlay H i).pull u).st x) Set.univ) :
    im u x ∈ A.good H ∅ := by
  have a := sm_open u (q:=x) rfl
  apply (axes_quot a.2 ((RingHom.ker_eq_bot_iff_eq_zero _).mpr (by
    intro z e; exact a.1 (e.trans (map_zero _).symm))).le bot_ne_top).mp
  simpa only [Set.compl_empty,Ideal.map_bot,←Idl.st_pull]

private lemma pack [Nice U] [CharZero k] (b : Border A c u)
    (blank : ∀ j, (A.W j).pull u = ⊤)
    {I : Type} [Finite I] {C : I → Cut U} (cross : Cross C)
    (ext : ∀ i, ∃ H : Idl A.X, H.LP ∧ H.pull u = sign (C i).s)
    {e : I → ℕ} (inj : Function.Injective e) (pos : ∀ i, 0 < e i)
    (small : ∀ i, e i < c) (s : Set I) :
    ∃ (B : Stage k) (v : U ⟶ B.X) (p : B.X ⟶ A.X), Border B c v ∧ v ≫ p = u ∧
      (∀ i ∈ s, (B.W (e i)).pull v = sign (C i).s) ∧
      (∀ j ∉ e '' s, (B.W j).pull v = ⊤) := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨A,u,𝟙 _,b,rfl,by simp,fun j _ => blank j⟩
  | @insert i s hi _ ih =>
    obtain ⟨B,v,p,d,a,w,z⟩ := ih
    have := d.op
    obtain ⟨H,l,r⟩ := ext i
    rw [← a, Idl.pull_comp] at r
    classical
    obtain ⟨D,y,q,g,t,f,h⟩ := d.insert (pos i) (small i) (l.pull p) (fun x => good_op (by
      apply (cross_iff.mp cross x).transfer (fun j m => j = if m = i then 0 else e m)
      · intro j _ ne
        rcases eq_or_ne j 0 with rfl|n
        · exact ⟨i,Set.mem_univ _,by simp [Stage.overlay,r],by simp⟩
        have : j ∈ e '' s := by
          by_contra nj; exact ne (by simp [Stage.overlay,n,z j nj])
        obtain ⟨m,hm,rfl⟩ := this
        exact ⟨m,Set.mem_univ _,by simp [Stage.overlay,n,w m hm],
          (_root_.ite_eq_right (show m ≠ i by rintro rfl; contradiction)).symm⟩
      · exact fun _ _ _ h h' => h.trans h'.symm))
    refine ⟨D,y,q ≫ p,g,by rw [← Category.assoc,t,a],?_,?_⟩
    · rintro m (rfl|hm)
      · exact f.trans r
      · rw [h (e m) (fun eq => hi ((inj eq) ▸ hm)),w _ hm]
    · rw [Set.image_insert_eq]
      exact fun j n => (h j (fun e => n (.inl e))).trans (z j (fun m => n (.inr m)))

private lemma extend_sign [Nice X] {v : U ⟶ X} [Op v]
    (d : Cut X) (mem : ∀ x, x ∈ Set.range (im v) ↔ x ∉ (sign d.s).V)
    (a : Cut U) (m : X.Pics) (h : v.pullCls m = a.L.cl) :
    ∃ H : Idl X, H.LP ∧ H.pull v = sign a.s := by
  let j := d.s.basicOpen.ι
  have range : Set.range (im v) = Set.range (im j) :=
    Eq.trans (Set.ext fun x => (mem x).trans ((Idl.not_mem ..).trans (sign_top _ _)))
      d.s.basicOpen.range_ι.symm
  obtain ⟨p,g⟩ := lift_op v (fun x => range.ge (Set.mem_range_self x))
  obtain ⟨q,r⟩ := lift_op j (fun x => range.le (Set.mem_range_self x))
  have : Mono v := (Sch.mono_scheme_iff v).mp inferInstance
  have id : q ≫ p = 𝟙 U := (cancel_mono v).mp (by rw [Category.assoc,g,r,Category.id_comp])
  obtain ⟨e⟩ : Nonempty ((a.L.pull p).Iso (m.rep.pull j)) := LineBundle.cl_eq.mp (by
    rw [LineBundle.cl_pull,LineBundle.cl_pull,m.cl_rep,← h,Sch.pullCls_pullCls,g])
  obtain ⟨n,t,s⟩ := (d.s.eventually_extend (e.sections (a.s.pull p))).exists
  refine ⟨_,sign_lp t,?_⟩
  have unit : (sign d.s).pull v = 1 := by
    rw [Idl.one_eq,Idl.unit]
    exact fun x => (mem _).mp (Set.mem_range_self x)
  have eq := congrArg sign s
  rw [sign_pull,sign_mul,sign_iso,sign_pull,sign_pull,sign_pow] at eq
  rw [← r,Idl.pull_comp,eq,Idl.pull_mul,←Idl.pull_comp,id,Idl.pull_id,
    ←Idl.pull_comp,r,Idl.pull_pow,unit,one_pow,mul_one]

variable [CharZero k]

omit [CharZero k] in
lemma open_mem {Z : QP k} (D : Boundary Z) (x : Z.space.scheme.left) :
    x ∈ D.openSub.opens ↔ ∀ i, x ∉ (sign (D.cut i).s).V := by
  have m := D.openSub.contains_local (Z.space.localPt x)
  rw [Z.space.support_localPt] at m
  exact m.symm.trans (forall_congr' fun i =>
    ((Idl.not_mem ..).trans (sign_unit _ (Z.space.localPt x))).symm)

abbrev Stage.qp (B : Stage k) : QP k := ⟨B.X,Nice.smooth,inferInstance,Nice.qp⟩

lemma Border.snc {Z : QP k} (E : Boundary Z)
    {j : Z ⟶ B.qp} (b : Border B c j.hom)
    {e : E.I → ℕ} (inj : Function.Injective e) (small : ∀ i, e i < c)
    (cuts : ∀ i, (B.W (e i)).pull j.hom = sign (E.cut i).s) :
    ∃ D : Boundary B.qp, D.Complement j ∧
      ∃ C : E.I → Cut B.X, Cross (Cut.join D.cut C) ∧
        ∀ i, Nonempty (((C i).pull j.hom).Iso (E.cut i)) := by
  choose F g using fun i => (B.cartier i).exists_cut
  let S := Set.Ico c B.age
  let z : S ⊕ E.I → ℕ := Sum.elim Subtype.val e
  have dis (a : S) (i) : a.val ≠ e i := ((small i).trans_le a.property.1).ne'
  have iz : Function.Injective z := by
    rintro (a|i) (b|l) eq
    · exact congrArg _ (Subtype.ext eq)
    · exact (dis _ _ eq).elim
    · exact (dis _ _ eq.symm).elim
    · exact congrArg _ (inj eq)
  have cross : Cross (Cut.join (fun a : S => F a) (F ∘ e)) := by
    rw [show Cut.join _ _ = (F ∘ z) from funext fun a => by cases a <;> rfl]
    exact cross_iff.mpr fun x => (B.axes x).transfer (fun a i => z a = i)
      (fun a _ _ => ⟨_,Set.mem_univ _,congrArg (Idl.st · x) (g _),rfl⟩)
      (fun _ _ _ m n => iz (m.trans n.symm))
  let D : Boundary B.qp := ⟨S,_,cross.select Sum.inl Sum.inl_injective⟩
  have := b.op
  refine ⟨D,QP.realizes_of_range _ _ (Set.ext fun x =>
    (b.mem x).trans (Iff.trans ?_ (open_mem D x).symm)), F ∘ e,cross,fun i => ?_⟩
  · change _ ↔ ∀ a : S, x ∉ (sign (F a).s).V
    simp only [g]
    refine ⟨fun h a => h _ a.property.1,fun h i hi => ?_⟩
    rcases lt_or_ge i B.age with l|l
    · exact h ⟨i,hi,l⟩
    · rw [Idl.not_mem,B.pad i l]
      rfl
  · apply cut_iso
    · change ((sign (F (e i)).s).pull _).Cartier
      rw [g]
      exact (B.cartier _).pull_open _
    · change (sign (F (e i)).s).pull _ = _
      rw [g,cuts]

private lemma resolve {Z T : QP k} (E : Boundary Z) (f : Z ⟶ T)
    [IsImmersion f.hom.scheme.left] (proj : T.Proj)
    (ext : ∀ i, ∃ m, f.hom.pullCls m = (E.cut i).L.cl) :
    ∃ (Y : QP k) (_ : Y.Proj) (j : Z ⟶ Y) (g : Y ⟶ T), j ≫ g = f ∧
      ∃ D : Boundary Y, D.Complement j ∧
        ∃ C : E.I → Cut Y.space, Cross (Cut.join D.cut C) ∧
          ∀ i, Nonempty (((C i).pull j.hom).Iso (E.cut i)) := by
  have : Nice Z.space := ⟨Z.smooth,Z.qp⟩
  have : Nice T.space := ⟨T.smooth,T.qp⟩
  obtain ⟨n,⟨z⟩⟩ := Finite.exists_equiv_fin E.I
  let e (i) := (z i).val + 1
  have inj : Function.Injective e := Nat.succ_injective.comp (Fin.val_injective.comp z.injective)
  have small (i) : e i < n+1 := Nat.succ_lt_succ (z i).isLt
  obtain ⟨A,v,p,b,x,blank,d,h⟩ := border f.hom (Nat.succ_pos n)
  have := b.op
  obtain ⟨B,w,q,b',y,cuts,_⟩ := pack b blank E.cross (fun i => by
    obtain ⟨m,r⟩ := ext i
    exact extend_sign d h _ (p.pullCls m) (by rw [Sch.pullCls_pullCls,x,r]))
      inj (fun _ => Nat.succ_pos _) small Set.univ
  exact ⟨B.qp,b'.proj,⟨w⟩,⟨q ≫ p⟩,by ext1; change w ≫ _ = _; rw [←Category.assoc,y,x],
    b'.snc E inj small (by simpa using cuts)⟩

open QP in
theorem main (U : QP k) (E : Boundary U)
    {I : Type} [Finite I] {Y : I → QP k}
    (f : ∀ i, U ⟶ Y i) (h : ∀ i, (Y i).Proj) :
    ∃ (X : QP k) (_ : X.Proj) (D : Boundary X) (j : U ⟶ X), D.Complement j ∧
      (∀ i, ∃ g : X ⟶ Y i, j ≫ g = f i) ∧
      ∃ C : E.I → Cut X.space, Cross (Cut.join D.cut C) ∧
        ∀ i, Nonempty (((C i).pull j.hom).Iso (E.cut i)) := by
  obtain ⟨ι,_,w,m⟩ := U.qp
  have lamp := (Lamp.of_very (PS.isVeryAmpleClosed k ι)).pull w
  choose n J fin v g using fun i => record lamp (E.cut i).L
  let P := fun i => ps k (J i)
  let T := (ps k ι).prod ((pi P).prod (pi Y))
  let u : U ⟶ T := prodLift ⟨w⟩ (prodLift (piLift fun i => ⟨v i⟩) (piLift f))
  let p : T ⟶ ps k ι := prodFst _ _
  let q (i) : T ⟶ P i := prodSnd _ _ ≫ prodFst _ _ ≫ piπ _ i
  have proj : T.Proj := (ps_proj k _).prod ((proj_pi fun i => ps_proj k _).prod (proj_pi h))
  have : IsImmersion (u.hom.scheme.left ≫ p.hom.scheme.left) := by
    rw [← Over.comp_left,← Sch.scheme_comp]
    exact m
  have := IsImmersion.of_comp u.hom.scheme.left p.hom.scheme.left
  obtain ⟨X,r,j,z,e,D,d,c⟩ := resolve E u proj (fun i => by
    refine ⟨(q i).hom.pullCls (PS.hyperplane k (J i)).cl -
      n i • p.hom.pullCls (PS.hyperplane k ι).cl,?_⟩
    rw [map_sub,map_nsmul,Sch.pullCls_pullCls,Sch.pullCls_pullCls,sub_eq_iff_eq_add]
    exact g i)
  exact ⟨X,r,D,j,d,fun i => ⟨z ≫ prodSnd _ _ ≫ prodSnd _ _ ≫ piπ _ i,
    by rw [← Category.assoc,e]; rfl⟩,c⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
