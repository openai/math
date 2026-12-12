module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PolarRich

/-!
# HodgeLaws descends to rich subgroups.
In particular MT groups.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp PositiveForms

attribute [local instance 100] LieRing.ofAssociativeRing

lemma PositiveForms.Paired.restrict {n m : Type} [Fintype n] [Fintype m]
    {B C : Matrix n n ℂ} (p : Paired B C)
    {R : Matrix n m ℂ} {A} (e : R * A = C * R) :
    Paired (Rᵀ * B * R) A := by
  unfold Paired at *
  rw [Matrix.mul_assoc, Matrix.mul_assoc (_ * B), e,
    Matrix.mul_assoc Rᵀ, ← Matrix.mul_assoc, ← transpose_mul,e,
    transpose_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Cᵀ, ← Matrix.mul_assoc (_ * B),p,Matrix.mul_assoc Rᵀ]

namespace Hodge

variable {G H : QGrp} {h : Hodge G} {k : Hodge H}
    {U : G.QSub} {V : H.QSub}

open scoped ComplexOrder

lemma Polar.restrict {j} {B} (p : k.Polar j B) (a : h.Alto j) (r : G.gal cc (h iDel) = h iDel)
    (l : G.V →ₗ[ℂ] H.V)
    (q : ∀ σ v, l (twist σ v) = twist σ (l v))
    (i : Function.Injective l)
    (e : ∀ t v, l (stdOp (h t) v) = stdOp (k t) (l v)) :
    ∃ C, h.Polar j C := by
  let R := LinearMap.toMatrix' l
  have rv (v) : R *ᵥ v = l v := LinearMap.toMatrix'_mulVec ..
  have qr : IsRationalPoint ℚ R := by
    intro σ _
    apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨v,ev⟩ := twist_surjective σ (Pi.single j 1 : G.V)
    rw [← ev, ← twist_matrix_mulVec,rv,rv,q]
  have m (t) : R * G.mat (h t) = H.mat (k t) * R := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,← mulVec_mulVec,rv,rv,← stdOp_eq,← stdOp_eq,e]
  have mi : R * h.J = k.J * R := m iDel
  refine ⟨Rᵀ * B * R,a,fun z => (p.arc z).restrict (m _),a.cog r,?_,p.felt.paired.restrict mi,?_⟩
  · intro σ hs
    rw [twist_matrix_mul,twist_matrix_mul,qr.transpose σ hs,qr σ hs,p.felt.rat σ hs]
  · have t : Rᵀ = Rᴴ := by rw [← show (twist cc R)ᵀ = Rᴴ from rfl, qr cc (.rat _)]
    rw [Matrix.mul_assoc,mi, ← Matrix.mul_assoc _ k.J,Matrix.mul_assoc _ B k.J,t]
    exact p.felt.pos.conjTranspose_mul_mul_same (fun x y ex => i (by rwa [← rv,← rv]))

lemma HodgeLaws.of_polar (r : h.Rich) (v : h.WeightReality U) (f : h.Frost)
    (pol : ∀ {T S j}, RadLayer U T S j →
      ∀ p : LieSubquotient T S, ∃ B, (h.map p.rep).Polar j B) :
    h.HodgeLaws U := by
  obtain ⟨R,q,hq⟩ := G.exists_red_quotient
  refine HodgeLaws.of_coreMixed v f hq ?_
  intro T S j l p b e
  obtain ⟨B,m⟩ := pol l p
  exact Hodge.coreMixed (f := b) (k := h.map p.rep) (v.chrome f hq).silver (r.push q _ (fun _ => rfl) hq.1)
    (fun t => congrArg (fun a : G.Rep p.n => a (h t)) e.symm) m

lemma HodgeLaws.pull (s : k.HodgeLaws V) (f : G.Hom H)
    (e : ∀ t, k t = f (h t)) (hf : Function.Injective f) (hc : G.Conn) (r : h.Rich) :
    h.HodgeLaws (f.pull V) := by
  obtain ⟨v,w⟩ := s.varnish.pull_chrome s.frost f e hf hc
  refine HodgeLaws.of_polar r v (w r) ?_
  intro T S j l p
  obtain ⟨T',S',l',t,b⟩ := l.emb v s.varnish f hf e
  obtain ⟨q⟩ := l'.plate s.varnish.drop
  obtain ⟨B,m,_⟩ := s.polar (.rad l') q
  have n := l.slab v
  refine m.restrict (n.alto p) ?_ (p.map q f) (p.map_gal q f)
    (p.map_inj q f t.le (inf_le_right.trans b.ge)) ?_
  · exact (n.bright p v iDel).trans (by rw [iDel_cc]; rfl)
  · intro a x
    change _ = stdOp (q.rep (k a)) _
    rw [e]
    exact p.map_intertwines q f t.le b.le _ _

lemma HodgeLaws.localize (s : h.HodgeLaws U) :
    h.localize.HodgeLaws (h.mumfordTate.inc.pull U) :=
  s.pull _ (fun _ => rfl) h.mumfordTate.injective h.conn_pigment h.rich_localize
