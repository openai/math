module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Open
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.PiTensor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Select

/-!
# Kernels for twisted bundles

Especially, kernel of a row of maps from a direct sum, locally
split by some summand; on this open the kernel is the sum of the
other summands.

We avoid descent. Discontinuously, choose tail projection P out of
the source so (row,P) is invertible; transport the kernel basis G
given by the second component of the inverse.
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber

variable {X Y : Scheme.{0}}

namespace Kernel
variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
variable {R S : Type*} [CommRing R] [CommRing S]

def Tail (F : Matrix j i R) (P : Matrix k i R) :=
  (fromRows F P).IsEquiv

variable [DecidableEq k]

structure Frame (F : Matrix j i R) (P : Matrix k i R) (G : Matrix i k R) : Prop where
  tail : Tail F P
  fg : F * G = 0
  pg : P * G = 1

variable {F : Matrix j i R} {P : Matrix k i R} {G : Matrix i k R}

lemma Frame.map (h : Frame F P G) (u : R →+* S) :
    Frame (F.map u) (P.map u) (G.map u) :=
  ⟨by rw [Tail,← fromRows_map]; exact h.tail.map u,
   by rw [← Matrix.map_mul,h.fg,rmap_zero],
   by rw [← Matrix.map_mul,h.pg,rmap_one]⟩

lemma Tail.frame (h : Tail F P) : ∃ G, Frame F P G := by
  classical
  obtain ⟨M,_,e⟩ := h.exists_inv
  let N : Matrix (j ⊕ k) k R := fromRows 0 1
  have : fromRows F P * (M * N) = N := by rw [← Matrix.mul_assoc,e,Matrix.one_mul]
  rw [fromRows_mul, fromRows_ext_iff] at this
  exact ⟨_,h,this.1,this.2⟩

omit [Fintype j] in
lemma Frame.core (h : Frame F P G) {T : Matrix i k R} (ht : F * T = 0) :
    G * (P * T) = T := by
  apply h.tail.mul_left_cancel
  rw [fromRows_mul,fromRows_mul,ht,← Matrix.mul_assoc,h.fg,Matrix.zero_mul,
    ← Matrix.mul_assoc,h.pg,Matrix.one_mul]

lemma Frame.change (h : Frame F P G) {Q : Matrix k i R} (q : Tail F Q) :
    (Q * G).IsEquiv := by
  obtain ⟨T,t⟩ := q.frame
  exact .of_inverse (P * T)
    (by rw [Matrix.mul_assoc,t.core h.fg,h.pg])
    (by rw [Matrix.mul_assoc,h.core t.fg,t.pg])

variable [DecidableEq j]

lemma Tail.trans {F' : Matrix j i R} (t : Tail F' P)
    {A : Matrix i i R} {B : Matrix j j R}
    (a : A.IsEquiv) (b : B.IsEquiv) (e : F' * A = B * F) :
    Tail F (P * A) := by
  have := (b.inv.fromBlocks (isEquiv_one (n := k))).mul (t.mul a)
  simpa [Tail,fromRows_mul,fromBlocks_mul_fromRows,e,← Matrix.mul_assoc,b.inv_mul] using this

variable [DecidableEq i]

lemma has_kernel {A : X.TB i} {B : X.TB j}
    {F} (f : A.Hom B F) (ex : ∃ P : Matrix k i X.R0, Tail F P) :
    ∃ K : X.TB k, ∀ {Y : Scheme.{0}} (u : Y ⟶ X) {C : Y.TB k} {Q},
      (A.pull u).Hom C Q → Tail (F.map u.r0) Q → (K.pull u).Isomorphic C := by
  obtain ⟨P,t⟩ := ex
  obtain ⟨G,h⟩ := t.frame
  let h0 := h.map X.v0
  let h1 := h.map X.v1
  let K : X.TB k := ⟨_, h0.change (h1.tail.trans A.equiv B.equiv f)⟩
  have g : K.Hom A G := by
    unfold TB.Hom
    dsimp [K]
    rw [Matrix.mul_assoc]
    exact h1.core (by rw [← Matrix.mul_assoc,f.eq,Matrix.mul_assoc,h0.fg,Matrix.mul_zero])
  exact ⟨K,fun u _ _ q t => ⟨_,q.mul (g.pull u),(h.map _).change t⟩⟩

omit [DecidableEq i] [DecidableEq j] [DecidableEq k] in
lemma has_tail {F : Matrix j i X.R0}
    (h : ∀ p : X.GeomPt, ∃ P : Matrix k i p.O, Tail (F.map p.r0) P) :
    ∃ P : Matrix k i X.R0, Tail F P := by
  choose P t using h
  refine ⟨R0.mat P, R0.isEquiv_iff.mpr fun p => ?_⟩
  rw [fromRows_map,R0.eval_mat]
  exact t p

def proj (e : k → i) : Matrix k i R :=
  (1 : Matrix i i R).submatrix e id

lemma tail_proj (e : (j ⊕ k) ≃ i)
    (t : (F.submatrix id (e ∘ Sum.inl)).IsEquiv) :
    Tail F (proj (e ∘ Sum.inr)) := by
  let M := fromRows F (proj (R := R) (e ∘ Sum.inr))
  have : (M.submatrix id e).IsEquiv := by
    rw [show M.submatrix id e =
      fromBlocks (F.submatrix id (e ∘ Sum.inl)) (F.submatrix id (e ∘ Sum.inr)) 0 1 by
        ext (x|x) (y|y) <;> simp [M,proj,one_apply],
      isEquiv_square,isUnit_iff_isUnit_det,det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
    exact t.det
  change M.IsEquiv
  simpa [submatrix_submatrix] using this.submatrix (.refl _) e.symm

variable {n : ℕ}

abbrev Block (n : ℕ) (j : Type) := (Σ _ : Fin n, j)

def split (a : Fin (n+1)) : (j ⊕ Block n j) ≃ Block (n+1) j :=
  .ofBijective (Sum.elim (fun x => ⟨a,x⟩) (fun x => ⟨a.succAbove x.1,x.2⟩)) (by
    constructor
    · rintro (x|⟨x,u⟩) (y|⟨y,v⟩) <;>
        simp [Fin.succAbove_ne,(Fin.succAbove_ne _ _).symm]
    · rintro ⟨b,v⟩
      obtain rfl|ne := eq_or_ne b a
      · exact ⟨Sum.inl v,rfl⟩
      obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq ne
      exact ⟨Sum.inr ⟨x,v⟩,rfl⟩)

theorem row {B : Fin (n+1) → X.TB j} {T : X.TB j}
    {f : Fin (n+1) → Matrix j j X.R0} (h : ∀ a, (B a).Hom T (f a))
    (loc : ∀ p : X.GeomPt, ∃ a, ((f a).map p.r0).IsEquiv) :
    ∃ K : X.TB (Block n j), ∀ {Y : Scheme.{0}} (u : Y ⟶ X) (a : Fin (n+1)),
      ((f a).map u.r0).IsEquiv →
      (K.pull u).Isomorphic (dsum fun b => (B (a.succAbove b)).pull u) := by
  let M : Matrix j (Block (n+1) j) X.R0 :=
    .of fun x y => f y.1 x y.2
  have m : (dsum B).Hom T M := hom_dsum_left.mpr h
  obtain ⟨K,eq⟩ := has_kernel (k := Block n j) m (has_tail fun p =>
    let ⟨a,piv⟩ := loc p
    ⟨_,tail_proj (split a) piv⟩)
  refine ⟨K,fun u a piv => eq u ?_ (tail_proj (split a) piv)⟩
  rw [pull_dsum]
  exact hom_dsum_right.mpr fun b => hom_dsum_pr _ (a.succAbove b)

end Kernel

/-! ### Gluing with a row on the core -/

variable {n : ℕ} {g : X.Gerb} {j : Type} [Fintype j] [DecidableEq j]

abbrev Other (a : Fin (n+1)) := {b // b ≠ a}

def others (U : Fin (n+1) → X.Opens) (a : Fin (n+1)) : X.Opens :=
  ⨅ b : Other a, U b

lemma core_le (U : Fin (n+1) → X.Opens) (a : Fin (n+1)) :
    iInf U ≤ others U a := le_iInf fun _ => iInf_le _ _

lemma other_le (U : Fin (n+1) → X.Opens) (a : Fin (n+1)) (b : Other a) :
    others U a ≤ U b := iInf_le _ b

abbrev cap (U W : X.Opens) := inc (inf_le_right : U ⊓ W ≤ W)

/-- Admissible new region. One entry of the kernel row, pivoting over W.
We choose such a W for each a; it may meet the defect of U a but must lie
in all other U b. -/
def Admissible (g : X.Gerb) (U : Fin (n+1) → X.Opens) (T : Tw (iInf U) j)
    (a : Fin (n+1)) (W : X.Opens) : Prop :=
  W ≤ others U a ∧
    ∃ (B : Tw (U a) j) (F : Matrix j j (iInf U).toScheme.R0),
      B.Charge (band g _) ∧
      (res (iInf_le U a) B).Hom T F ∧
      (F.map (cap W _).r0).IsEquiv

variable {U W : Fin (n+1) → X.Opens}

lemma glue_admissible [Nonempty j] (pos : 0 < n) {T : Tw (iInf U) j}
    (h : ∀ a, Admissible g U T a (W a)) (cov : iInf U ≤ iSup W) :
    ExistsOn g (iSup W) := by
  choose B F charge hom piv using fun a => (h a).2
  have sub (a b) (ne : b ≠ a) : W a ≤ U b := (h a).1.trans (other_le U a ⟨b,ne⟩)
  have loc (p : (iInf U).toScheme.GeomPt) : ∃ a, ((F a).map p.r0).IsEquiv := by
    obtain ⟨a,pw⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (cov (show p.center.val ∈ iInf U from p.center.property))
    obtain ⟨q,rfl⟩ := geomPt_push_exists (cap (W a) _) p
      ⟨⟨_,pw,p.center.property⟩,Subtype.ext (Scheme.homOfLE_apply ..)⟩
    exact ⟨a,by
      rw [← isEquiv_map_bijective_iff (q.bijective_mapO _), ← rmap_sq (eval_r0 q _)]
      exact (piv a).map _⟩
  obtain ⟨K,eq⟩ := Kernel.row hom loc
  have : NeZero n := ⟨pos.ne'⟩
  have : Nonempty (Kernel.Block n j) := ⟨⟨0,Classical.arbitrary _⟩⟩
  refine around_core W K (fun a => ?_) (fun a b ne => le_iInf fun c => ?_)
  · let D (b : Fin n) := res (sub a _ (a.succAbove_ne b)) (B _)
    refine ⟨dsum D,(charge_dsum D).mpr (fun _ => charge_res _ (charge _)),?_⟩
    rw [overlap₁,res,pull_dsum]
    simpa only [cap,D, res, ← pull_comp,inc_comp] using (eq (cap _ _) a (piv a)).symm
  · obtain rfl|d := eq_or_ne a c
    · exact inf_le_right.trans (sub b _ ne)
    · exact inf_le_left.trans (sub a _ (Ne.symm d))

/-! ### Making an admissible region

Over the intersection of all other domains, frame a positive twist of
the tensor product of the other n bundles near any requested finite
set. This gives a map on the core (tensor with the missing bundle).
-/

open OAI.NumberTheory.Transcendence

variable [IsNoetherian X] {L : X.Line} {S : Set X}

lemma select_core (amp : L.IsAmple) {Z V : X.Opens} (z : Z ≤ V)
    {A : Tw V j} (h : A.Neutral) (sf : S.Finite) (s : S ⊆ V) :
    ∃ (W : X.Opens) (C : X.TB j) (F : Matrix j j Z.toScheme.R0),
      S ⊆ W ∧ W ≤ V ∧ C.Neutral ∧
      (C.pull Z.ι).Hom (res z A) F ∧ (F.map (cap W _).r0).IsEquiv := by
  have : CompactSpace V.toScheme := inferInstanceAs (CompactSpace (V : Set X))
  obtain ⟨m,F,D,d,f,e⟩ := select_neg h (amp.pull_immersion V.ι)
    (sf.preimage V.ι.isOpenEmbedding.injective.injOn)
  let W := V.ι ''ᵁ D
  let C := (1 : X.TB j).twist (L^m)⁻¹
  refine ⟨W,C,F.map (inc z).r0,
    fun x hx => ⟨⟨x,s hx⟩,d hx,rfl⟩, ?_, Charge.twist neutral_one _,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  · rw [← inc_ι z,pull_comp]
    unfold C
    rw [pull_twist,pull_one,map_inv,map_pow]
    exact f.pull _
  · rw [← rmap_comp,← Hom.r0_comp]
    refine e _ ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,yd,eq⟩ := x.property.1
    convert! yd using 1
    apply Subtype.ext
    rw [cap,inc_comp]
    exact (Scheme.homOfLE_apply ..).trans eq.symm

lemma admissible (amp : L.IsAmple) (hg : g^n = 1) {I : Fin (n+1) → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    {E : ∀ a, Tw (U a) (I a)} (h : ∀ a, (E a).Charge (band g _))
    {a : Fin (n+1)} (sf : S.Finite) (s : S ⊆ others U a) :
    ∃ W, S ⊆ (W : X.Opens) ∧
      Admissible g U (TB.tprod fun b => res (iInf_le U b) (E b)) a W := by
  let A := TB.tprod fun b : Other a => res (other_le U a b) (E b)
  have card : Fintype.card (Other a) = n := by
    exact (Fintype.card_subtype_compl (· = a)).trans (by rw [Fintype.card_subtype_eq]; simp)
  have ha : A.Neutral := by
    have q := charge_tprod fun b : Other a => charge_res (other_le U a b) (h b)
    rw [Finset.prod_const,Finset.card_univ,card,band,← map_pow,hg,map_one] at q
    exact q
  obtain ⟨W,C,F,sw,w,c,f,t⟩ := select_core amp (core_le U a) ha sf s
  dsimp only [A] at f
  simp only [res,pull_tprod,← pull_comp,inc_comp] at f
  rw [tprod_split _ a]
  let B₀ := (E a).tensor (C.pull (U a).ι)
  have hb : B₀.Charge (band g _) := by
    simpa using (h a).tensor (Neutral.pull c (U a).ι)
  let e := (Equiv.piSplitAt a I).symm
  refine' ⟨W,sw,w,B₀.reindex e,_,hb.reindex _,?_,?_⟩
  rotate_left
  · rw [res,pull_reindex]
    unfold B₀
    rw [pull_tensor, ← pull_comp, inc_ι]
    exact ((hom_id _).tensor f).reindex e e
  · rw [← submatrix_map,rmap_kronecker,rmap_one]
    exact (isEquiv_one.kronecker t).submatrix _ _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
