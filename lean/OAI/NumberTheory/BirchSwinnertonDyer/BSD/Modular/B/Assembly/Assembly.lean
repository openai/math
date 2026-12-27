module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Hull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Planning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Portal.Force

/-!
# Assembly of finite patching
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Assembly

open Nat (Primes)

section

variable {p : Primes} {X : Start p} {S Q : Finset Primes}
    {c : (q : Primes) → Mode p q}
    {V : Type} [AddCommGroup V] [Module ℤ_[p] V]
    {m b N d : ℕ} {H : AddSubgroup V} {a : Deck p m Q → AddMonoid.End V}
    {t : Gℚ → AddMonoid.End V} {f : AddMonoid.End V}

/-- Open up a lit component, allowing extra spectrum points. -/
lemma via_model
    (st : Stage H a t X.r.tr b N)
    (lit : Lit X S Q m c H a t d)
    (extra : Finset (GRep Gℚ (Cp p))) (ok : ∀ σ ∈ extra, Point X S Q c σ)
    {P : Prop}
    (cont : ∀ {Z : Finset (GRep Gℚ (Cp p))}, extra ⊆ Z →
      ∀ {T : Type} [CommRing T] [TopologicalSpace T] [Algebra ℤ_[p] T]
      [IsTopologicalRing T] [T2Space T] [ContinuousSMul ℤ_[p] T] [Module.Finite ℤ_[p] T]
      {k : Residue p T} {ρ : GRep Gℚ T} {f},
      TraceModel X S Q c Z k ρ → Portal H a t X.r.tr b N d f k ρ.tr → P) : P := by
  classical
  obtain ⟨f,hf,ht,w,Z,hZ,van⟩ := lit
  have ne : Z.Nonempty := by
    by_contra hn
    obtain ⟨x,hx,-,nx⟩ := w
    exact nx (by simpa using van 1 (fun σ hσ => (hn ⟨σ,hσ⟩).elim) x hx)
  have pts (σ : ↥(Z ∪ extra)) : Point X S Q c σ.val :=
    (Finset.mem_union.mp σ.prop).elim (hZ _) (ok _)
  refine Image.use_model (ne.mono Finset.subset_union_left) pts ?_
  intro T _ _ _ _ _ _ _ k ρ m
  refine cont (f := f) Finset.subset_union_right m
    ⟨st,hf,ht,w,m.residue,m.toLift.tr,m.traces,fun u hu => van u ?_⟩
  intro σ hσ
  obtain ⟨g,hg⟩ := m.sees σ (Finset.mem_union_left _ hσ)
  rw [← u.map_eval _ g _ hg,hu,map_zero]

variable {Z : Finset (GRep Gℚ (Cp p))}
    {T : Type} [CommRing T] [TopologicalSpace T] [Algebra ℤ_[p] T]
    [IsTopologicalRing T] [T2Space T] [ContinuousSMul ℤ_[p] T] [Module.Finite ℤ_[p] T]
    {k : Residue p T} {ρ : GRep Gℚ T}
    (model : TraceModel X S Q c Z k ρ)
    (stage : Portal H a t X.r.tr b N d f k ρ.tr)
    {e : ℕ} (bg : Budget X S Q e)
    (hp : p ∈ S) (valid : ∀ q ∈ S, q ≠ p → (c q).Valid (X.r.loc q))
    {r : ℕ} (pos : 0 < r) (hm : Portal.cost p Q.card b N d * r ≤ m)

include model

include bg in
lemma hull :
    ∃ h : Hull X S c e k, ∃ u : S → (Mat T)ˣ,
      ∀ q, h.y q = frame (ρ.loc q) (u q) := by
  obtain ⟨u,x,eu,van,gen⟩ := model.toLift.frames model.traces model.unram bg model.residue
  refine ⟨⟨model.residue, _, ?_, ?_, x, gen, van⟩, u, fun _ => rfl⟩
  · intro q
    simpa only [eu,frame_one] using (model.toLift.localize q).reframe (u q)
  · exact fun q hq => allows_frame _ (model.allows q q.prop hq)


include pos in
lemma truncate (j : T →ₐ[ℤ_[p]] Mini p r) :
    ∃ ρ', X.MiniLift ρ' ∧ Along ρ ρ' j := by
  let ρ' := ρ.change j.toRingHom (alg_continuous j)
  have w : Along ρ ρ' j := fun _ => rfl
  refine ⟨ρ', ⟨pos,fun g => ?_,?_,fun g i t => ?_⟩,w⟩
  · rw [← w,← AlgHom.map_det,model.cyclo,AlgHom.commutes]
  · rw [← w,model.cc]
    exact signMat_map j.toRingHom
  · rw [← w]
    exact (model.residue.map j _ _).trans (model.toLift.entry ..)

omit model [T2Space T] [ContinuousSMul ℤ_[p] T] [Module.Finite ℤ_[p] T] in
lemma fits {ρ' : GRep Gℚ (Mini p r)} {q : Primes}
    (y : GRep (Gq q) ℤ_[p]) {j : T →ₐ[ℤ_[p]] Mini p r} (mj : Along ρ ρ' j)
    (u : (Mat T)ˣ) (h : Along (frame (ρ.loc q) u) (y.extend (Mini p r)) j) :
    Mini.Fits ρ' y := by
  refine ⟨(mapUnit j u)⁻¹, fun g => ?_⟩
  rw [← h,frame_apply,map_conjugate,(mj.loc q) g,conjugate_apply,GRep.loc_apply]
  generalize mapUnit j u = v
  simp [mul_assoc]

include bg stage hp valid pos hm

lemma synth (y : (q : Primes) → GRep (Gq q) ℤ_[p])
    (hy : ∀ q ∈ S, LocalRestore (X.r.loc q) (y q))
    (hc : ∀ q ∈ S, q ≠ p → (c q).Allows (y q)) :
    ∃ x ∈ H, Shallow p a (Portal.cost p Q.card b N d * r) x ∧
      addOrderOf x = p.val^r ∧
      ∃ ρ' : GRep Gℚ (Mini p r), X.MiniLift ρ' ∧ Mini.Eigen t ρ' x ∧
        ∀ q ∈ S, Mini.Fits ρ' (y q) := by
  obtain ⟨h,u,hu⟩ := hull model bg
  refine h.join (Hull.ground (fun q => y q) (fun q => hy q q.prop)
    (fun q => hc q q.prop)) ?_
  intro A _ _ _ _ _ _ _ kA L π ev onto left right
  obtain ⟨P,C,full⟩ := L.cover bg hp valid
  obtain ⟨x,hx,sh,ord,j,eq,jx⟩ :=
    stage.force L.residue P ev rfl π onto C full pos hm
  obtain ⟨ρ',m',mj⟩ := truncate model pos j
  refine ⟨x,hx,sh,ord,ρ',m',fun g => ?_,?_⟩
  · rw [← mj.tr]; exact jx g
  intro q hq
  let v : S := ⟨q,hq⟩
  change Mini.Fits _ (y v)
  refine fits _ mj (u v) ?_
  rw [← hu]
  intro g
  have e : ev.mapMatrix (L.y v g) = y v g := right v g
  rw [← left v g, GRep.extend_apply,← e]
  exact Matrix.ext fun i j => eq _


lemma restore {σ : GRep Gℚ ℤ_[p]} (hσ : σ.extend (Cp p) ∈ Z) :
    ∃ x ∈ H, Shallow p a (Portal.cost p Q.card b N d * r) x ∧
      addOrderOf x = p.val^r ∧
      ∀ g, t g x = σ.tr g • x := by
  obtain ⟨h,_⟩ := hull model bg
  obtain ⟨ev,he⟩ := model.specialize hσ
  obtain ⟨P,C,full⟩ := h.cover bg hp valid
  obtain ⟨x,hx,sh,ord,j,eq,jx⟩ :=
    stage.force h.residue P ev rfl (AlgHom.id ..) (fun y => ⟨y,rfl⟩) C full pos hm
  exact ⟨x,hx,sh,ord,fun g =>
    (jx g _ (by rw [← he]; exact (eq _).symm)).symm⟩

omit model stage valid pos hm

lemma fills (m : ℕ) : Fills X S Q m (Portal.cost p Q.card) := by
  intro V _ _ H a t b N d c st valid lit r pos hm
  constructor
  · intro y hy hc
    exact via_model st lit ∅ (by simp) (fun _ => fun model stage =>
      synth model stage bg hp valid pos hm y hy hc)
  · classical
    intro σ hσ hu hc
    refine via_model st lit {σ.extend (Cp p)} ?_ (fun sub => fun model stage =>
      restore model stage bg hp valid pos hm (sub (Finset.mem_singleton_self _)))
    intro σ' h'
    obtain rfl := Finset.mem_singleton.mp h'
    exact Point.of_restore hσ hu hc

end

public theorem patch {p : Primes} (X : Start p) (S : Finset Primes) (hp : p ∈ S)
    (hu : ∀ v ∉ S, X.r.UnramAt v) :
    Patches X S := by
  obtain ⟨e,h⟩ := planning X S hp hu
  refine ⟨3*S.card+e+1, Portal.cost p (3*S.card+e+1), Portal.cost_pos p _, ?_⟩
  intro m avoid
  obtain ⟨Q,d,tw,bg⟩ := h m avoid
  exact ⟨Q,bg.eq,d,tw,by rw [← bg.eq]; exact fills bg hp m⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Assembly
