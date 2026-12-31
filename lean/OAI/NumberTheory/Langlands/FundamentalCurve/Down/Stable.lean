module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LocalData
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Steps
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Stability under localized arrows determines and constructs invariant cuts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}}
variable [Abel G] {A : Diagram d G} (r : Patch A) {K L : ∀ W, Sb (A W)}

theorem Invariant.stable (h : Invariant A K) : r.Stable K := by
  intro W V f hf
  obtain ⟨_, g, a, ha, e⟩ := r.frac hf
  convert (h.sec g).seq (h.rev a ha)
  rw [← e, Mor.seq_assoc]
  rw [show A.map a ≫ₐ ha.iso.inv = _ from ha.iso.hom_inv]
  simp

namespace Patch

lemma has_i₀ (W u) : r.has (i₀ A W u) := r.sec _
lemma has_i₁ (W u) : r.has (i₁ A W u) := r.sec _

/-! The elementary retraction step, applied here to propagate cut conditions. -/

/-- With base known at one width, propagate a property from a width to
any width locally retracting from two copies. -/
theorem extend {P : Width d → Prop} {W} (h : P W)
    (step : ∀ V U (f g : Mor (A U) (A V)) (f' g' : Mor (A V) (A U)),
      r.has f → r.has g → r.has f' → r.has g' → (f ≫ₐ f') + (g ≫ₐ g') = aid _ → P V → P U) :
    ∀ V, P V := by
  refine twice_steps h ?_ ?_
  · intro V u
    obtain ⟨f, g, hf, hg, e⟩ := r.split V u
    exact step _ _ _ _ _ _ hf hg (r.neg (r.has_i₁ ..)) (r.has_i₀ ..) (by
      simpa only [pquo, bip.lift_desc] using e)
  · intro V u
    obtain ⟨f, g, hf, hg, e⟩ := r.retract V u
    exact step _ _ _ _ _ _ (r.has_i₀ ..) (r.has_i₁ ..) hf hg (by
      simpa only [pinc, bip.lift_desc] using e)

variable {r}

lemma Stable.le (h : r.Stable K) (p : r.Stable L) {W} (hk : K W ≤ L W) :
    K ≤ L := by
  refine r.extend hk ?_
  intro V U f g f' g' hf hg hf' hg' e ih x hx
  have a := p hf' (ih (h hf hx))
  have b := p hg' (ih (h hg hx))
  rw [← Mor.aid_apply x, ← e, Mor.add_apply, Mor.seq_apply, Mor.seq_apply]
  exact (L U).add_mem a b

/-- Extend assuming stability under local ends at one width. -/
lemma exists_of_end {W} {X : Sb (A W)}
    (hx : ∀ f, r.has f → f.Sends X X) :
    ∃ K : ∀ V, Sb (A V), K W = X ∧ r.Stable K := by
  let P (V) (x : El (A V)) := ∀ f : Mor (A V) (A W), r.has f → f x ∈ X
  have atW (x) : x ∈ X ↔ P W x := by
    refine ⟨fun h f hf => hx f hf h, fun h => ?_⟩
    simpa using h _ (r.id W)
  have stable {V U} {f : Mor (A V) (A U)} (hf : r.has f) {x} (h : P V x) :
      P U (f x) := by
    intro g hg
    rw [← Mor.seq_apply]
    exact h _ (r.seq hf hg)
  have existsK : ∀ V, ∃ K : Sb (A V), ∀ x, x ∈ K ↔ P V x := by
    refine r.extend (W := W) ⟨X, atW⟩ ?_
    rintro V U f g f' g' hf hg hf' hg' e ⟨K, hK⟩
    refine ⟨f.pull K ⊓ g.pull K, fun x => ?_⟩
    change f x ∈ K ∧ g x ∈ K ↔ _
    rw [hK, hK]
    refine ⟨?_, fun h => ⟨stable hf h, stable hg h⟩⟩
    rintro ⟨a,b⟩ p hp
    rw [← Mor.aid_apply x, ← e, Mor.add_apply, Mor.seq_apply, Mor.seq_apply, Mor.map_add]
    exact X.add_mem (stable hf' a p hp) (stable hg' b p hp)
  choose K hK using existsK
  refine ⟨K, Sb.ext ?_, ?_⟩
  · intro x; rw [hK, atW]
  · intro V U f hf x hxV
    rw [hK] at hxV ⊢
    exact stable hf hxV

/-! Square-splitting equalities on cuts. -/

lemma Stable.lift (h : r.Stable K) {W V} {f g : Mor (A W) (A V)}
    (hf : r.has f) (hg : r.has g) :
    (bip.lift f g).Sends (K W) ((K V).prod (K V)) := by
  intro x hx
  simpa using (And.intro (h hf hx) (h hg hx))

lemma Stable.desc (h : r.Stable K) {W V} {f g : Mor (A W) (A V)}
    (hf : r.has f) (hg : r.has g) :
    (bip.desc f g).Sends ((K W).prod (K W)) (K V) := by
  intro x hx
  rw [bip.desc_apply]
  exact (K V).add_mem (h hf hx.1) (h hg hx.2)

lemma Stable.pinc_pull (h : r.Stable K) (W u) :
    (pinc A W u).pull ((K (W + twice u)).prod (K (W + twice u))) = K W := by
  refine le_antisymm ?_ (h.lift (r.has_i₀ ..) (r.has_i₁ ..))
  obtain ⟨f,g,hf,hg,e⟩ := r.retract W u
  intro x hx
  rw [← Mor.aid_apply x, ← e, Mor.seq_apply]
  exact h.desc hf hg hx

lemma Stable.pquo_push (h : r.Stable K) (W u) :
    (pquo A W u).push ((K W).prod (K W)) = K (W + twice u) := by
  refine le_antisymm (Mor.sends_iff_push.mp (h.desc (r.neg (r.has_i₁ ..)) (r.has_i₀ ..))) ?_
  obtain ⟨f,g,hf,hg,e⟩ := r.split W u
  exact fun x hx => ⟨_, h.lift hf hg hx, by rw [← Mor.seq_apply, e, Mor.aid_apply]⟩

variable [Measured G]

lemma Stable.rank (h : r.Stable K) (W V) : (len G).sb (K W) = (len G).sb (K V) := by
  refine FA.const (F := fun W => (len G).sb (K W)) ?_ (fun _ => (len G).sb_nonneg _) W V
  intro X u
  have m := r.short X u
  have e := (len G).sb_push_add (pquo A (X + twice u) u)
    ((K (X + twice u)).prod (K _))
  rw [h.pquo_push, ← m.exact.range, ← Mor.push_pull, h.pinc_pull,
    (len G).sb_push_monic m.monic, (len G).sb_prod] at e
  dsimp
  rw [two_mul, ← e, add_comm]

end Patch

theorem Invariant.of_rank [Measured G]
    (rank : ∀ W V, (len G).sb (K W) = (len G).sb (K V))
    (s : ∀ {W V} (f : Division.Arrow W V), (A.map f).Sends (K W) (K V)) : Invariant A K := by
  refine ⟨s, ?_⟩
  intro W V f i
  have e : (A.map f).push (K W) = K V :=
    (len_faithful G).sb_eq (Mor.sends_iff_push.mp (s f))
      (((len G).sb_push_monic i.monic _).trans (rank W V))
  rw [← e]
  rintro _ ⟨x, h, rfl⟩
  change i.iso.inv (i.iso.hom x) ∈ _
  rw [i.iso.hom_inv_apply]
  exact h

theorem Patch.Stable.invariant [Measured G] {r : Patch A} (h : r.Stable K) :
    Invariant A K :=
  .of_rank h.rank (fun f => h (r.sec f))

variable {W : Width d}

/-- Intrinsic local criterion for extending a cut. -/
theorem Patch.invAt_iff [Measured G] (X : Sb (A W)) :
    InvAt A W X ↔ ∀ f, r.has f → f.Sends X X := by
  constructor
  · rintro ⟨_,i,rfl⟩ _ h; exact i.stable r h
  · intro s
    obtain ⟨T, e, h⟩ := Patch.exists_of_end s
    exact ⟨T, h.invariant, e⟩

namespace Invariant

theorem bot : Invariant A ⊥ where
  sec _ := Mor.sends_iff_pull.mpr bot_le
  rev _ _ := Mor.sends_iff_pull.mpr bot_le

theorem top : Invariant A ⊤ where
  sec _ := Mor.sends_iff_push.mpr le_top
  rev _ _ := Mor.sends_iff_push.mpr le_top

theorem inf (h : Invariant A K) (k : Invariant A L) : Invariant A (K ⊓ L) where
  sec f _ x := ⟨h.sec f x.1, k.sec f x.2⟩
  rev f i _ x := ⟨h.rev f i x.1, k.rev f i x.2⟩

omit [Division] in
private lemma sends_sup {X Y : G} {f : Mor X Y} {U V : Sb X} {U' V' : Sb Y}
    (hu : f.Sends U U') (hv : f.Sends V V') : f.Sends (U ⊔ V) (U' ⊔ V') := by
  rintro _ ⟨x,h,y,k,rfl⟩
  exact ⟨_,hu h,_,hv k,(f.map_add ..).symm⟩

theorem sup (h : Invariant A K) (k : Invariant A L) : Invariant A (K ⊔ L) where
  sec f := sends_sup (h.sec f) (k.sec f)
  rev f i := sends_sup (h.rev f i) (k.rev f i)

include r

theorem le_iff (h : Invariant A K) (k : Invariant A L) (W) :
    K W ≤ L W ↔ K ≤ L :=
  ⟨(h.stable r).le (k.stable r), fun h => h W⟩

theorem unique (h : Invariant A K) (k : Invariant A L) (e : K W = L W) :
    K = L :=
  le_antisymm ((h.le_iff r k W).mp e.le) ((k.le_iff r h W).mp e.ge)

theorem rank [Measured G] (h : Invariant A K) (W V) :
    (len G).sb (K W) = (len G).sb (K V) :=
  (h.stable r).rank W V

end Invariant

theorem Patch.len_eq [Measured G] (r : Patch A) (W V) : len G (A W) = len G (A V) := by
  simpa using Invariant.top.rank r W V

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
