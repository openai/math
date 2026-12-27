module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Music.Beat
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps.Music.Beat

open Module

variable {R S : Type} [CommRing R] [CommRing S] {I J : Tracks}
  {M : Music R I} {N : Music R J} {M' : Music S I} {N' : Music S J}

open scoped Classical

/-- Left module: degree one, plus the dual of right degree two. -/
abbrev Stage (M : Music R I) (N : Music R J) := M.C.X1 × (N.C.X2 →ₗ[R] R)

variable (b : Beat M N)

def flip : Beat N M where
  low := -b.high.flip
  mid := b.mid.flip
  high := -b.low.flip
  low_diff x y := by simp [b.high_diff]
  high_diff x y := by
    simpa using (neg_eq_of_add_eq_zero_left (b.low_diff y x))

def mark : M.C.X0 →ₗ[R] Stage M N := M.C.d0.prod b.low

def coat : Stage M N →ₗ[R] Stage N M →ₗ[R] R := LinearMap.mk₂ _
  (fun x y => b.mid x.1 y.1 + x.2 (N.C.d1 y.1) + y.2 (M.C.d1 x.1))
  (by intros; simp; abel) (by intros; simp [mul_add])
  (by intros; simp; abel) (by intros; simp [mul_add])

lemma coat_apply x y :
    b.coat x y = b.mid x.1 y.1 + x.2 (N.C.d1 y.1) + y.2 (M.C.d1 x.1) :=
  rfl

lemma flip_coat x y : b.flip.coat x y = b.coat y x := add_right_comm _ _ _

lemma coat_left x y : b.coat (b.mark x) y = 0 := by
  change b.mid (M.C.d0 x) _ + b.low x _ + y.2 (M.C.d1 (M.C.d0 x)) = _
  rw [b.low_diff,M.C.sq,map_zero,add_zero]

lemma coat_right x y : b.coat x (b.flip.mark y) = 0 := by
  rw [← flip_coat,coat_left]

namespace Perfect

variable {k : Type} [Field k] {M : Music k I} {N : Music k J}
    {b : Beat M N} (h : b.Perfect)
include h

lemma left : Function.Injective b.mark := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx =>
    h.low_left x (congrArg Prod.fst hx) fun y =>
      DFunLike.congr_fun (congrArg Prod.snd hx) y

lemma right : Function.Injective b.flip.mark := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy =>
    h.high_right y (congrArg Prod.fst hy) fun x =>
      neg_eq_zero.mp (DFunLike.congr_fun (congrArg Prod.snd hy) x)

lemma radical (u : Stage M N) (hu : ∀ v, b.coat u v = 0) :
    ∃ x, b.mark x = u := by
  rcases u with ⟨x,a⟩
  simp only [coat_apply] at hu
  have hx : M.C.d1 x = 0 := by
    refine M.b2.ext_elem fun i => ?_
    simpa using hu (0,M.b2.dualBasis i)
  obtain ⟨s,rfl⟩ := h.mid_left x hx fun y hy => by simpa [hy] using hu (y,0)
  let W : Submodule k (Dual k N.C.X2) := (LinearMap.ker M.C.d0).map b.low
  suffices a - b.low s ∈ W by
    obtain ⟨t,ht,et⟩ := this
    change M.C.d0 t = 0 at ht
    exact ⟨t+s, Prod.ext ((map_add M.C.d0 _ _).trans (by rw [ht, zero_add]))
      ((map_add b.low _ _).trans (by rw [et,sub_add_cancel]))⟩
  have := N.finite2
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W), Submodule.mem_dualAnnihilator]
  intro y hy
  rw [Submodule.mem_dualCoannihilator] at hy
  obtain ⟨t,rfl⟩ := h.low_right y fun z hz => hy _ ⟨z,hz,rfl⟩
  rw [LinearMap.sub_apply, sub_eq_zero, ← add_right_inj (a := b.mid (M.C.d0 s) t), b.low_diff]
  simpa using hu (t,0)

end Perfect

/-- Reference basis. -/
def stand (M : Music R I) (N : Music R J) : Basis (I.I1 ⊕ J.I2) R (Stage M N) :=
  M.b1.prod N.b2.dualBasis

variable {b : Beat M N} {b' : Beat M' N'} {σ : R →+* S}
  (f : Map σ M M') (g : Map σ N N')

def onDual (_ : Map σ N N') :
    (N.C.X2 →ₗ[R] R) →ₛₗ[σ] N'.C.X2 →ₗ[S] S :=
  byEar σ N.b2.dualBasis N'.b2.dualBasis

lemma onDual_eval l y : onDual g l (g.m.f2 y) = σ (l y) := by
  have he : InTune N.b2.dualBasis N'.b2.dualBasis (onDual g) := InTune.byEar'
  let w : R →ₛₗ[σ] S := { σ with map_smul' := fun a x => map_mul σ a x }
  refine DFunLike.congr_fun (N.b2.ext (f₁ := (onDual g l).comp g.m.f2)
    (f₂ := w.comp l) ?_) y

  intro i
  rw [LinearMap.comp_apply,g.m_b2]
  change _ = σ (l _)
  simpa [Basis.dualBasis_repr] using he.repr_apply l i

def send : Stage M N →ₛₗ[σ] Stage M' N' where
  toFun x := (f.m.f1 x.1, onDual g x.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma tune : InTune (stand M N) (stand M' N') (send f g) := by
  rintro (i|j) <;> simp [stand,send,onDual]
  simpa using byEar_basis σ N.b2.dualBasis N'.b2.dualBasis j

namespace Specializes

variable {f g} (h : b.Specializes b' f g)
include h

lemma flip : b.flip.Specializes b'.flip g f where
  low _ _ := by simp [Beat.flip,h.high]
  mid _ _ := h.mid _ _
  high _ _ := by simp [Beat.flip,h.low]

lemma mark x : send f g (b.mark x) = b'.mark (f.m.f0 x) := by
  refine Prod.ext (f.m.comm0 x).symm (g.b2.ext fun y =>
    (onDual_eval g (b.low x) y).trans (h.low x y).symm)

lemma coat x y :
    b'.coat (send f g x) (send g f y) = σ (b.coat x y) := by
  simp [coat_apply,send,h.mid,f.m.comm1,g.m.comm1,onDual_eval]
end Specializes


variable (b : Beat M N) {α : Type}

abbrev Order (I J : Tracks) (α : Type) :=
  I.I1 ⊕ J.I2 ≃ I.I0 ⊕ α

/-- Complete the marked columns. -/
def columns (v : α → Stage M N) : I.I0 ⊕ α → Stage M N :=
  Sum.elim (b.mark ∘ M.b0) v

variable [Fintype α] [DecidableEq α]

def vol (e : Order I J α) (v : α → Stage M N) : R :=
  ((stand M N).reindex e).det (b.columns v)

def tone (v : α → Stage M N) (w : α → Stage N M) : R :=
  (Matrix.of fun i j => b.coat (v i) (w j)).det

lemma tone_flip (v : α → Stage M N) (w : α → Stage N M) :
    b.flip.tone w v = b.tone v w := by
  unfold tone
  rw [← Matrix.det_transpose]
  simp only [flip_coat]
  rfl

namespace Specializes

variable {b : Beat M N} {f g} (h : b.Specializes b' f g)
include h

lemma vol (e : Order I J α) (v : α → Stage M N) :
    σ (b.vol e v) = b'.vol e (send f g ∘ v) := by
  have h' : InTune ((stand M N).reindex e) ((stand M' N').reindex e) (send f g) := by
    intro i
    rw [Basis.reindex_apply,Basis.reindex_apply,tune f g _]
  unfold Beat.vol
  rw [← h'.det]
  congr 1
  funext i; cases i
  · simp [columns,h.mark]
  · rfl

lemma tone (v : α → Stage M N) (w : α → Stage N M) :
    σ (b.tone v w) = b'.tone (send f g ∘ v) (send g f ∘ w) := by
  unfold Beat.tone
  rw [σ.map_det]
  congr 1
  ext
  exact (h.coat ..).symm

end Specializes

lemma home {e : Order I J α} {v} (h : IsUnit (b.vol e v)) :
    ∃ c : Basis (I.I0 ⊕ α) R (Stage M N), (∀ i, c (.inl i) = b.mark (M.b0 i)) ∧
      ∀ i, c (.inr i) = v i := by
  obtain ⟨li,sp⟩ := (((stand M N).reindex e).is_basis_iff_det).mpr h
  exact ⟨Basis.mk li sp.ge, by simp [columns]⟩

section field
variable {k : Type} [Field k] {M : Music k I} {N : Music k J}
  (b : Beat M N)

lemma complete (e : Order I J α) (h : Function.Injective b.mark) :
    ∃ v, b.vol e v ≠ 0 := by
  let r := b.mark.range
  have := Module.Finite.of_basis (stand M N)
  obtain ⟨a,ha⟩ := Interlude.exists b.mark r.mkQ M.b0 (finBasis k _) h
    (LinearMap.exact_iff.mpr r.ker_mkQ) r.mkQ_surjective
  let B := (stand M N).reindex e
  let j : Fin (finrank k ((Stage M N) ⧸ r)) ≃ α := Fintype.equivOfCardEq <| by
    have h := Fintype.card_congr (a.indexEquiv B)
    rwa [Fintype.card_sum,Fintype.card_sum,add_right_inj] at h
  let A := a.reindex (Equiv.sumCongr (.refl _) j)
  refine ⟨A ∘ .inr, ?_⟩
  have : b.columns (A ∘ .inr) = A := by
    funext i
    cases i with
    | inr _ => rfl
    | inl i => simpa [columns,A] using ha.left i
  rw [vol,this]
  exact (B.isUnit_det _).ne_zero

lemma tone_ne (hp : b.Perfect)
    {e : Order I J α} {e' : Order J I α} {v w}
    (hv : b.vol e v ≠ 0) (hw : b.flip.vol e' w ≠ 0) :
    b.tone v w ≠ 0 := by
  intro h
  obtain ⟨c,cl,cr⟩ := b.home (isUnit_iff_ne_zero.mpr hv)
  obtain ⟨d,dl,dr⟩ := b.flip.home (isUnit_iff_ne_zero.mpr hw)
  obtain ⟨z,hz,eq⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have ra : b.coat (∑ i, z i • v i) = 0 := by
    refine d.ext ?_
    rintro (i|i)
    · rw [dl,coat_right,LinearMap.zero_apply]
    · simpa [dr, Matrix.vecMul, dotProduct] using congrFun eq i
  obtain ⟨x,hx⟩ := hp.radical _ (DFunLike.congr_fun ra)
  apply hz
  funext i
  rw [← M.b0.sum_repr x] at hx
  rw [map_sum] at hx
  simpa [← cl,← cr,Finsupp.single_apply] using congrArg (c.coord (.inr i)) hx.symm

end field

lemma change_left {e : Order I J α} {v} (hv : IsUnit (b.vol e v))
    (v' : α → Stage M N) :
    ∃ r : R, b.vol e v' = b.vol e v * r ∧ ∀ w, b.tone v' w = r * b.tone v w := by
  obtain ⟨c,cl,cr⟩ := b.home hv
  let T := c.toMatrix (b.columns v')
  refine ⟨T.toBlocks₂₂.det, ?_, ?_⟩
  · let B := (stand M N).reindex e
    have h := DFunLike.congr_fun (B.det.eq_smul_basis_det c) (b.columns v')
    change b.vol e v' = B.det c * c.det _ at h
    rw [Basis.det_apply c] at h
    have h₁ : T.toBlocks₁₁ = 1 := by
      ext i j
      change c.repr (b.mark (M.b0 j)) (.inl i) = _
      simp [← cl,Finsupp.single_apply,Matrix.one_apply,eq_comm]
    have h₂ : T.toBlocks₂₁ = 0 := by
      ext i j
      change c.repr (b.mark (M.b0 j)) (.inr i) = 0
      simp [← cl]
    change _ = _ * T.det at h
    rw [← T.fromBlocks_toBlocks,h₁,h₂,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one,one_mul] at h
    have : b.columns v = c := by
      funext i
      cases i
      · exact (cl _).symm
      · exact (cr _).symm
    rw [h,vol,this]
  · intro w
    unfold tone
    rw [← Matrix.det_transpose T.toBlocks₂₂, ← Matrix.det_mul]
    congr 1
    ext i j
    rw [Matrix.of_apply,Matrix.mul_apply]
    conv_lhs => rw [← c.sum_repr (v' i),Fintype.sum_sum_type]
    simp [cl,cr,b.coat_left]
    rfl

lemma perform {e : Order I J α} {e' : Order J I α} {v w}
    (hv : IsUnit (b.vol e v)) (hw : IsUnit (b.flip.vol e' w)) {u : R}
    (h : u * b.vol e v * b.flip.vol e' w = b.tone v w)
    (v' w') : u * b.vol e v' * b.flip.vol e' w' = b.tone v' w' := by
  obtain ⟨r,a,f⟩ := b.change_left hv v'
  obtain ⟨s,c,g⟩ := b.flip.change_left hw w'
  rw [a,c,f,← b.tone_flip,g,b.tone_flip,← h]
  ring

def Amplifies (e : Order I J α) (e' : Order J I α) (u : R) : Prop :=
  ∃ v w, IsUnit (b.vol e v) ∧ IsUnit (b.flip.vol e' w) ∧
    u * b.vol e v * b.flip.vol e' w = b.tone v w

lemma Amplifies.unique {b : Beat M N} {e : Order I J α} {e' : Order J I α} {u u' : R}
    (h : b.Amplifies e e' u) (h' : b.Amplifies e e' u') : u = u' := by
  obtain ⟨v,w,hv,hw,eq⟩ := h
  obtain ⟨_,_,hv',hw',eq'⟩ := h'
  exact hv.mul_right_cancel (hw.mul_right_cancel (eq.trans (b.perform hv' hw' eq' v w).symm))

variable {k : Type} [Field k] {X : Music k I} {Y : Music k J}
    {b : Beat M N} {c : Beat X Y} {τ : R →+* k}
    {f : Map τ M X} {g : Map τ N Y}

lemma lift_complete (hs : Function.Surjective τ) (hu : ∀ x, τ x ≠ 0 → IsUnit x)
    (h : b.Specializes c f g)
    (e : Order I J α) (hc : Function.Injective c.mark) :
    ∃ v, IsUnit (b.vol e v) := by
  obtain ⟨v₀,hv₀⟩ := c.complete e hc
  choose v hv using fun i => (tune f g).surjective hs (v₀ i)
  exact ⟨v,hu _ (by rwa [h.vol, show send f g ∘ v = v₀ from funext hv])⟩

lemma amplify (hs : Function.Surjective τ) (hu : ∀ x, τ x ≠ 0 → IsUnit x)
    (h : b.Specializes c f g) (hp : c.Perfect) (e : Order I J α) (e' : Order J I α) :
    ∃ u : Rˣ, b.Amplifies e e' u := by
  obtain ⟨v,hv⟩ := lift_complete hs hu h e hp.left
  obtain ⟨w,hw⟩ := lift_complete hs hu h.flip e' hp.right
  have ht : IsUnit (b.tone v w) := by
    apply hu
    rw [h.tone]
    exact c.tone_ne hp (e:=e) (e':=e') (by rw [← h.vol]; exact (hv.map τ).ne_zero)
      (by rw [← h.flip.vol]; exact (hw.map τ).ne_zero)
  let u := ht.unit / hw.unit / hv.unit
  have eu : (u:R) * b.vol e v * b.flip.vol e' w = b.tone v w := by
    have : u * hv.unit * hw.unit = ht.unit := by simp [u]
    exact congrArg Units.val this
  exact ⟨u,v,w,hv,hw,eu⟩

end BSD.P6.LocalEps.Music.Beat

namespace BSD.P6.LocalEps.Music.Beat

open Module

variable {R S : Type} [CommRing R] [CommRing S] {I J : Tracks}
  {M : Music R I} {N : Music R J} {M' : Music S I} {N' : Music S J}

open scoped Classical

/-- Index set for the tail columns of a completion; order: cohomology
basis, lifts, dual coordinates. -/
abbrev Tail (I J : Tracks) (ι : Type) := (ι ⊕ I.I2) ⊕ J.I2

variable {ι α : Type} (b : Beat M N)

/-- Fix the reference orientation to match costs. -/
def order (h : I.Balanced ι) (p : Tail I J ι ≃ α) : Order I J α :=
  let q := h.order.trans (Equiv.sumAssoc ..)
  (q.sumCongr (.refl _)).trans
    ((Equiv.sumAssoc ..).trans ((Equiv.refl _).sumCongr p))

structure Riff (M : Music R I) (x : Basis ι R M.C.H1) where
  low : ι → M.C.Z
  high : I.I2 → M.C.X1
  lo i : M.C.q1 (low i) = x i
  hi i : M.C.d1 (high i) = M.b2 i

namespace Riff

lemma make (h : M.C.Pure) (x : Basis ι R M.C.H1) : Nonempty (Riff M x) := by
  choose low lo using fun i => M.C.q1_surjective (x i)
  choose high hi using fun i => h.surjective (M.b2 i)
  exact ⟨low,high,lo,hi⟩

variable {x : Basis ι R M.C.H1} (v : Riff M x)

def play (N : Music R J) : Tail I J ι → Stage M N :=
  Sum.elim (fun i => (Sum.elim (fun j => (v.low j : M.C.X1)) v.high i, 0))
    (fun j => (0, N.b2.dualBasis j))

lemma vol [Fintype α] [DecidableEq α] [Fintype ι]
    (hI : I.Balanced ι) (h : M.C.Pure) (p : Tail I J ι ≃ α) :
    b.vol (order hI p) (v.play N ∘ p.symm) = M.rawCost x := by
  rw [Beat.vol,Basis.det_reindex,Basis.det_apply]
  let c := b.columns (v.play N ∘ p.symm) ∘ order hI p
  let col := M.cols v.low v.high ∘ hI.order
  have left (i) : (c (.inl i)).1 = col i := by
    simp [c,order,col]
    rcases hI.order i with ((j|j)|j) <;> simp [cols,columns,play,mark]
  have right (j) : c (.inr j) = stand M N (.inr j) := by
    simp [c,order,stand,columns,play]
  let A := (stand M N).toMatrix c
  have s : A.toBlocks₁₁ = M.b1.toMatrix col := by
    ext i j
    change (stand M N).repr _ (.inl i) = _
    rw [stand,Basis.prod_repr_inl,left]
    rfl
  have z : A.toBlocks₁₂ = 0 := by
    ext i j
    change (stand M N).repr _ (.inl i) = 0
    simp [right]
  have t : A.toBlocks₂₂ = 1 := by
    ext i j
    change (stand M N).repr _ (.inr i) = _
    simp [right,Matrix.one_apply,Finsupp.single_apply,eq_comm]
  change A.det = _
  rw [← A.fromBlocks_toBlocks,s,z,t,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  unfold col
  rw [← Basis.det_apply, M.det_cols hI h x,show M.C.q1 ∘ v.low = x from funext v.lo,
    show M.C.d1 ∘ v.high = M.b2 from funext v.hi]
  rw [Basis.det_self,Basis.det_self,mul_one,mul_one]

end Riff

def shuffle (I J : Tracks) (ι : Type) : Tail J I ι ≃ Tail I J ι :=
  (Equiv.sumAssoc ..).trans
    (((Equiv.refl _).sumCongr (Equiv.sumComm ..)).trans (Equiv.sumAssoc ..).symm)

variable [Fintype ι] [DecidableEq ι]

lemma sing {x : Basis ι R M.C.H1} {y : Basis ι R N.C.H1}
    (v : Riff M x) (w : Riff N y) :
    b.tone (v.play N) (w.play M ∘ (shuffle I J ι).symm) =
    (Matrix.of (fun i j => b.h1 (x i) (y j))).det := by
  let A := Matrix.of fun i j => b.coat (v.play N i) (w.play M ((shuffle I J ι).symm j))
  have h₁ : A.toBlocks₂₁ = 0 := by
    ext i j
    change A (.inr i) (.inl j) = 0
    cases j <;> simp [A,Riff.play,shuffle,coat_apply]
  have h₂ : A.toBlocks₂₂ = 1 := by
    ext i j
    change A (.inr i) (.inr j) = _
    simp [A,Riff.play,shuffle,coat_apply,w.hi,Finsupp.single_apply,eq_comm,Matrix.one_apply]
  have h₃ : A.toBlocks₁₁.toBlocks₁₂ = 0 := by
    ext i j
    change A (.inl (.inl i)) (.inl (.inr j)) = 0
    simp [A,Riff.play,shuffle,coat_apply]
  have h₄ : A.toBlocks₁₁.toBlocks₂₂ = 1 := by
    ext i j
    change A (.inl (.inr i)) (.inl (.inr j)) = _
    simp [A,Riff.play,shuffle,coat_apply,v.hi,Finsupp.single_apply,Matrix.one_apply]
  change A.det = _
  rw [← A.fromBlocks_toBlocks,h₁,h₂,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,
    ← A.toBlocks₁₁.fromBlocks_toBlocks,h₃,h₄,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  congr 1
  ext i j
  rw [Matrix.of_apply,← v.lo,← w.lo,h1_repr]
  change A (.inl (.inl i)) (.inl (.inl j)) = _
  simp [A,Riff.play,shuffle,coat_apply]

/-- The scalar from completed bases (required for balanced shapes only). -/
def Intrinsic (ι : Type) [Fintype ι] [DecidableEq ι] (u : R) : Prop :=
  ∀ (i : I.Balanced ι) (j : J.Balanced ι),
    b.Amplifies (order i (.refl _)) (order j (shuffle I J ι)) u

variable {b : Beat M N} {u u' : R}

lemma Specializes.intrinsic {b' : Beat M' N'} {σ : R →+* S}
    {f : Map σ M M'} {g : Map σ N N'}
    (h : b.Specializes b' f g) (hu : b.Intrinsic ι u) :
    b'.Intrinsic ι (σ u) := by
  intro i j
  obtain ⟨v,w,hv,hw,eq⟩ := hu i j
  refine ⟨send f g ∘ v,send g f ∘ w, ?_⟩
  rw [← h.vol, ← h.flip.vol, ← h.tone, ← eq,map_mul,map_mul]
  exact ⟨hv.map σ,hw.map σ,rfl⟩

lemma Intrinsic.measures (h : b.Intrinsic ι u) :
    b.Measures ι u := by
  intro K _ τ X Y c f g hc hX hY x y
  have i := X.balanced hX x
  have j := Y.balanced hY y
  obtain ⟨_,_,hv,hw,eq⟩ := hc.intrinsic h i j
  obtain ⟨v⟩ := Riff.make hX x
  obtain ⟨w⟩ := Riff.make hY y
  rw [← c.sing v w, ← v.vol c i hX (.refl _), ← w.vol c.flip j hY (shuffle I J ι)]
  exact c.perform hv hw eq _ _

end BSD.P6.LocalEps.Music.Beat

namespace BSD.P6.LocalEps

namespace Music.Beat

variable {R k : Type} [CommRing R] [Field k] {I J : Tracks}
  {M : Music R I} {N : Music R J} {M' : Music k I} {N' : Music k J}

/-- Residual perfectness gives a determinant pairing unit. -/
theorem unit {b : Beat M N} {b' : Beat M' N'} {σ : R →+* k}
    (hs : Function.Surjective σ)
    (hu : ∀ x, σ x ≠ 0 → IsUnit x)
    {f : Map σ M M'} {g : Map σ N N'}
    (h : b.Specializes b' f g)
    (hp : b'.Perfect)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ u : Rˣ, b.Intrinsic ι u := by
  classical
  by_cases he : I.Balanced ι ∧ J.Balanced ι
  · obtain ⟨u,hu⟩ := amplify hs hu h hp (order he.1 (.refl _)) (order he.2 (shuffle I J ι))
    exact ⟨u, fun _ _ => hu⟩
  · exact ⟨1,fun i j => (he ⟨i,j⟩).elim⟩

end BSD.P6.LocalEps.Music.Beat

end OAI.NumberTheory.BirchSwinnertonDyer
