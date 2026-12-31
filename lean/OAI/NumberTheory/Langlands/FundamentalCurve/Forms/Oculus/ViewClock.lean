module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.View
import Mathlib.MeasureTheory.MeasurableSpace.Card

/-!
# Clock path witnesses use at most continuum many parameters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites Cardinal Filter

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}


namespace Oculus

abbrev rf (v : Oculus R) : v.A →+* R := v.f.hom.toRingHom

open MeasurableSpace in
lemma card_event : #Event ≤ 𝔠 := by
  obtain ⟨⟨_,h,e⟩⟩ := (inferInstance : MeasurableSpace.CountablyGenerated ℝ)
  unfold Event
  rw [e]
  have := h.to_subtype
  exact cardinal_measurableSet_le_continuum (mk_le_aleph0.trans aleph0_le_continuum)

lemma strings {ι : Type} (h : #ι ≤ 𝔠) : #(ℕ → ι) ≤ 𝔠 := by
  simpa [mk_arrow] using (power_le_power_right (c := ℵ₀) h)

lemma mask_inj (v : Oculus R) {p q : Mask v.A} (h : p.map v.rf = q.map v.rf) : p = q := by
  ext s
  exact v.inj (congrArg (fun a : Mask R => a s) h)

lemma sees_mask (p : Mask R) : ∀ᶠ v in views R, ∃ q : Mask v.A, q.map v.rf = p := by
  filter_upwards [sees_family card_event p.toFun]
  rintro v ⟨f,hf⟩
  refine ⟨⟨f,?_,?_,?_⟩,Mask.ext _ _ hf⟩
  · intro s t
    exact v.inj <| by rw [hf, map_mul, hf, hf]; exact p.inf _ _
  · intro s
    exact v.inj <| by rw [hf, map_sub, map_one, hf]; exact p.compl _
  · intro s h
    exact v.inj <| by rw [hf, map_zero]; exact p.null h

variable {ι : Type} [Countable ι] {p : Mask R} {x : ι → R}


lemma when {P : Prop} {Q : P → Oculus R → Prop} (h : ∀ hp, ∀ᶠ v in views R, Q hp v) :
    ∀ᶠ v in views R, ∀ hp, Q hp v := by
  by_cases hp : P
  · filter_upwards [h hp] with v hv
    exact fun _ => hv
  · simp [hp]

lemma sees_packs {c} (h : p.Packs x c) :
    ∀ᶠ v in views R, ∀ (q : Mask v.A) (y : ι → v.A),
      q.map v.rf = p → (∀ i, v.f (y i) = x i) → q.Packs y c := by
  have aux (s : ℕ → Event) (l : ℕ → Option ι) (hd : Pairwise fun i j => Disjoint (s i) (s j))
      (hs : Summable (fun n => mass (s n) * (l n).elim 1 c)) : ∀ᶠ v in views R, ∃ b, ∀ n,
      p (s n) * v.f b = p (s n) * (l n : Option ι).elim 0 x := by
    obtain ⟨a,ha⟩ := h.2 s l hd hs
    filter_upwards [sees a]
    rintro v ⟨b,rfl⟩
    exact ⟨b,ha⟩
  have sz := strings (ι := Option ι) (mk_le_aleph0.trans aleph0_le_continuum)
  filter_upwards [many (strings card_event) fun s => many sz fun l => when fun hd =>
    when fun hs => aux s l hd hs]
  rintro v hv q y rfl hy
  refine ⟨h.1, fun s l hd hs => ?_⟩
  obtain ⟨b,hb⟩ := hv s l hd hs
  refine ⟨b,fun n => v.inj ?_⟩
  rw [map_mul, map_mul]
  have e : v.f ((l n).elim 0 y) = (l n).elim 0 x := by
    cases l n
    · exact map_zero _
    · exact hy _
  rw [e]
  exact hb n

lemma sees_packable (h : p.Packable x) :
    ∀ᶠ v in views R, ∀ (q : Mask v.A) (y : ι → v.A),
      q.map v.rf = p → (∀ i, v.f (y i) = x i) → q.Packable y := by
  obtain ⟨_,h⟩ := h
  filter_upwards [sees_packs h] with v hv q y e i
  exact ⟨_,hv q y e i⟩

lemma reflects_detects (v : Oculus R) {q : Mask v.A} {a b s w z}
    (h : Detects (q.map v.rf) (v.f a) (v.f b) s (v.f w) (fun i => v.f (z i))) :
    Detects q a b s w z := by
  intro n
  exact v.inj <| by simpa only [map_mul,map_pow,map_sub,map_one] using! h n

lemma clock_inj (v : Oculus R) {a b : Clock v.A} (h : a.map v.rf = b.map v.rf) : a = b :=
  Clock.ext (mask_inj v (congrArg Clock.mask h))
    (funext fun i => v.inj (congrArg (fun z => z.r i) h))

lemma sees_clock (a : Clock R) : ∀ᶠ v in views R, ∃ b : Clock v.A, b.map v.rf = a := by
  have aux p q (hp : p ≠ q) s (hs : Thin s) : ∀ᶠ v in views R, ∃ w z,
      Detects a.mask (a.r p) (a.r q) s (v.f w) (fun i => v.f ((z : ℕ → v.A) i)) := by
    obtain ⟨w,z,h⟩ := a.detects hp hs
    filter_upwards [sees w, sees_count z]
    rintro v ⟨w,rfl⟩ ⟨z',hz⟩
    exact ⟨w,z',by rwa [funext hz]⟩
  filter_upwards [countably fun p => countably fun q => when fun hp =>
      many (strings card_event) fun s => when fun hs => aux p q hp s hs,
    sees_mask a.mask, sees_count a.r]
  rintro v hv ⟨m,hm⟩ ⟨r,hr⟩
  refine ⟨⟨m,r,?_⟩,Clock.ext hm (funext hr)⟩
  intro p q hp s hs
  obtain ⟨w,z,h⟩ := hv p q hp s hs
  exact ⟨w,z,v.reflects_detects (by rwa [hm,hr,hr])⟩

variable {a b : Clock R}

lemma sees_transfer (h : a.Transfers b) :
    ∀ᶠ v in views R, ∀ a' b' : Clock v.A,
      a'.map v.rf = a → b'.map v.rf = b → a'.Transfers b' := by
  have dvd p : ∀ᶠ v in views R, ∀ a' b' : Clock v.A, a'.map v.rf = a → b'.map v.rf = b →
      ∃ n : ℕ, ∃ t, 0 < n ∧ b'.r p ^ n = a'.r p * t ∧
        a'.mask.Packable (fun j : ℕ => t ^ j) := by
    obtain ⟨n,t,hn,e,pk⟩ := h.dvd p
    filter_upwards [sees t, sees_packable pk]
    rintro v ⟨t,rfl⟩ H a' b' rfl rfl
    exact ⟨n,t,hn,v.inj (by rw [map_pow,map_mul]; exact e),H _ _ rfl (fun j => map_pow ..)⟩
  have det p q (hp : p ≠ q) s (hs : Thin s) : ∀ᶠ v in views R, ∀ a' b' : Clock v.A,
      a'.map v.rf = a → b'.map v.rf = b → ∃ w z, Detects b'.mask (b'.r p) (b'.r q) s w z ∧
        a'.mask.Packable (fun n : ℕ => w ^ n) ∧ a'.mask.Packable z := by
    obtain ⟨w,z,H,hw,hz⟩ := h.detects hp hs
    filter_upwards [sees w,sees_count z,sees_packable hw,sees_packable hz]
    rintro v ⟨w,rfl⟩ ⟨y,hy⟩ W Z a' b' rfl rfl
    refine ⟨w,y,v.reflects_detects ?_,W _ _ rfl (fun n => map_pow ..),Z _ _ rfl hy⟩
    rw [funext hy]
    exact H
  filter_upwards [countably dvd,
    countably fun p => countably fun q => when fun hp =>
      many (strings card_event) fun s => when fun hs => det p q hp s hs] with v D H a' b' ea eb
  exact ⟨fun p => D p _ _ ea eb, fun hp _ hs => H _ _ hp _ hs _ _ ea eb⟩

lemma sees_path (h : a.Path b) :
    ∀ᶠ v in views R, ∀ a' b' : Clock v.A,
      a'.map v.rf = a → b'.map v.rf = b → a'.Path b' := by
  induction h with
  | refl =>
    exact Eventually.of_forall fun v a' b' h h' =>
      (clock_inj v (h.trans h'.symm)) ▸ Relation.ReflTransGen.refl
  | @tail b c _ h ih =>
    filter_upwards [ih,sees_clock b,sees_transfer h.1,sees_transfer h.2]
    rintro v H ⟨b',eb⟩ f g a' c' ea ec
    exact (H _ _ ea eb).tail ⟨f _ _ eb ec,g _ _ ec eb⟩

end Oculus
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
