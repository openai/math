module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Orchard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Heat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StageSplit
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Planting orchards via stage compression
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open CategoryTheory Shadow Cardinal

variable {k : Type} [Field k] (X : Desk k) (S : X.B.State)

/-- Candidate action at a grade: realized in a state and with agreement except
on countably many rows. -/
private structure Candidate (ρ : (X.see S).total →ₐ[k] X.D.R) : Prop where
  rat : X.meter.Rational ρ
  map : ∃ (T : X.B.State) (f : X.state S ⟶ X.state T),
    (∀ x, ρ ((X.see S).inc x) = X.observe T (f x)) ∧
      ∃ J : Set X.pool.I, J.Countable ∧ ∀ (t : Finset X.pool.I), Disjoint ↑t J →
        ∀ x, x ∈ S.word t → T.values (f x) = S.values x

private lemma rootCandidate [X.Valid] (hr : (X.see S).Rational) :
    Candidate X S (X.see S).eval := by
  have : (X.see S).meter.Regular := Valid.regular (X := X)
  exact ⟨Probe.rational_eval hr, S, 𝟙 _, (X.see S).eval_inc, ∅, Set.countable_empty,
    fun _ _ _ _ => rfl⟩

private lemma realizes {ρ} (h : Candidate X S ρ) : X.Realizes S ρ := by
  obtain ⟨T, f, he, J,hJ,hf⟩ := h.map
  have hlt : #J < X.pool.κ :=
    (mk_le_aleph0_iff.mpr hJ.to_subtype).trans_lt
      (aleph0_le_continuum.trans_lt X.pool.large)
  obtain ⟨p,hp⟩ := X.B.row_avoiding J hlt
  refine ⟨T,f,fun x => (he x).symm,p,?_⟩
  ext x : 2
  obtain ⟨w,hw⟩ := Stage.Chart.cover x
  have hpw := X.B.rowMap_mem hw p
  have hd : Disjoint (w.map p.emb : Set X.pool.I) J := by
    refine Set.disjoint_left.mpr (fun i hi => ?_)
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact hp j
  exact T.values_injective (hf _ hd (X.put S (X.row p x)) (Stage.Obs.safe hpw))

private lemma commute_state (T : X.B.State) {ρ : (X.see S).total →ₐ[k] X.D.R}
    {f : X.state S ⟶ X.state T}
    (he : ∀ x, ρ ((X.see S).inc x) = X.observe T (f x)) (x y) :
    Commute (ρ x) (X.observe T y) := by
  obtain ⟨a,b,hb,hx⟩ := (X.see S).surj x
  apply (((X.see S).unit_inc b).mpr hb |>.map ρ).mul_right_cancel
  have com t : Commute (ρ ((X.see S).inc t)) (X.observe T y) :=
    he t ▸ (Commute.all _ _).map (X.observe T)
  rw [mul_assoc, (com b).symm.eq, ← mul_assoc, ← map_mul, hx, (com a).eq]
  rw [mul_assoc, ← map_mul, hx]

private def Sparse {T : X.B.State} (f : X.state S ⟶ X.state T) : Prop :=
  ∃ J : Set X.pool.I, J.Countable ∧ ∀ (t : Finset X.pool.I), Disjoint ↑t J →
    ∀ x, x ∈ S.word t → T.values (f x) = S.values x

private lemma sparse_comp {T U : X.B.State} {f : X.state S ⟶ X.state T} {g : X.state T ⟶ X.state U}
    (hf : Sparse X S f) (hg : Sparse X T g) : Sparse X S (f ≫ g) := by
  obtain ⟨i,hi,hf⟩ := hf
  obtain ⟨j,hj,hg⟩ := hg
  refine ⟨_,hi.union hj, fun t h x hx => ?_⟩
  have e := hf t (h.mono_right Set.subset_union_left) x hx
  exact (hg t (h.mono_right Set.subset_union_right) (f x)
    ((T.mem_word _ _).mpr (e.symm ▸ (S.mem_word _ _).mp hx))).trans e

variable {G : Ground} {A : Arena G} {W : Wires A k}
  {P : Pool W.Live} {M : Type} {m : M → Model k P}
variable (B : Stage m) (a : M) (s : Scores A (m a).R)
  (d : Deco (CommAlgCat.of k B.Chart))

/-- A desk over wires. -/
public abbrev onWires : Desk k := ⟨_,_,_,_,B,a,_,_,s,d⟩

public theorem planted_onWires
    [W.Laws] [(onWires B a s d).Valid]
    {F : W.Frame (m a)} (good : F.Good s) (kerSplit : W.KerSplit)
    (splits : F.StateSplittable' B a s) (heats : F.Heats s)
    (rat : ∀ {I} {x}, x ∈ B.bg I → s.rat (x a)) :
    (onWires B a s d).Planted := by
  let X := onWires B a s d
  have : s.Play (m a) := Valid.play (X := X)
  intro S
  let H := {ρ // Candidate X S ρ}
  have hr : (X.see S).Rational := by
    intro x
    obtain ⟨_,hx⟩ := S.cover x
    exact rat (Stage.Safe.bg hx)
  let root : H := ⟨_,rootCandidate X S hr⟩
  have branch (g : H) b : ∃ i j : H, F.Forks s g.1 b i.1 j.1 := by
    rcases (s.rank_nonneg (g.1 b)).eq_or_lt with hg|hg
    · exact ⟨g,g, .inr ⟨.inl hg.symm, rfl, rfl⟩⟩
    rcases (s.rank_le_one (g.1 b)).eq_or_lt with hg'|hg'
    · exact ⟨g,g, .inr ⟨.inr hg', rfl, rfl⟩⟩
    obtain ⟨T,f,hf,hs⟩ := g.2.map
    obtain ⟨w,hw⟩ := (m a).cover (g.1 b)
    obtain ⟨U,V,u,v,σ,τ,h,-,-,eqn,j,hj,-,sp,-⟩ :=
      splits T g.1 b ∅ (commute_state X S T hf)
        (by simpa using P.pos) ⟨_,by simp,hw⟩ (g.2.rat b) hg hg'
    have hfk : F.Forks s g.1 b σ τ := .inl h
    refine ⟨⟨σ,?_⟩,⟨τ,?_⟩,.inl h⟩
    · exact ⟨fun x => (hfk.rat good (g.2.rat x)).1, U, f ≫ CommAlgCat.ofHom u,
        fun x => (eqn _ _ (hf x)).1, sparse_comp X S hs
        ⟨j,hj,fun t ht x hx => (sp t ht x hx).1⟩⟩
    · exact ⟨fun x => (hfk.rat good (g.2.rat x)).2, V, f ≫ CommAlgCat.ofHom v,
        fun x => (eqn _ _ (hf x)).2, sparse_comp X S hs
        ⟨j,hj,fun t ht x hx => (sp t ht x hx).2⟩⟩
  obtain ⟨grove,size,ann,forks⟩ := Wires.Frame.exists_grove good kerSplit
    (fun g : H => g.1) (fun g => g.2.rat) branch
  refine ⟨⟨H,grove,Subtype.val,root,rfl,fun g => g.2.rat,size,ann,?_,
    heats grove _ (fun g => g.2.rat) size (fun g x => (ann g x).mp) forks,
    fun g => realizes X S g.2⟩⟩
  intro g h r x
  change IsUnit (g.1 x) → IsUnit (h.1 x)
  rw [← s.rank_eq_one, ← s.rank_eq_one]
  induction r with
  | refl => exact id
  | trans _ _ ih jh => exact fun hx => jh (ih hx)
  | ker => exact fun hx => ((forks _ _).full good hx).1
  | quot => exact fun hx => ((forks _ _).full good hx).2
