module

public import OAI.NumberTheory.Langlands.Covers.Cover
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ModelA.Pair

/-!
# Consequences of realization of covers
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Covers

open scoped Ac

variable {C : Ac} (S : Covers C) {X Y Z W : C}

/-- Locally zero. -/
def Null (f : Mor X Y) : Prop :=
  ∃ (Z : C) (e : Mor Z X), S.cov e ∧ e ≫ₐ f = 0

theorem null_zero (X Y : C) : S.Null (0 : Mor X Y) :=
  ⟨_, _, S.id X, Mor.seq_zero ..⟩

theorem lifts_of_factor {f : Mor X Y} {g : Mor Z Y} (h : Mor Z X) (e : h ≫ₐ f = g) :
    S.Lifts f g :=
  ⟨_, _, h, S.id Z, by rw [e, Mor.aid_seq]⟩

theorem lifts_zero (f : Mor X Y) (Z) : S.Lifts f (0 : Mor Z Y) :=
  S.lifts_of_factor 0 (Mor.zero_seq ..)

theorem zero_lifts_iff (X) (g : Mor Z Y) :
    S.Lifts (0 : Mor X Y) g ↔ S.Null g := by
  constructor
  · rintro ⟨_,_,_,he,eq⟩
    rw [Mor.seq_zero] at eq
    exact ⟨_,_,he,eq.symm⟩
  · rintro ⟨_,_,he,eq⟩
    exact ⟨_,_,0,he,by rw [eq,Mor.seq_zero]⟩

variable {S} {f : Mor X Y} {g : Mor Z Y}

theorem Null.lifts (h : S.Null g) (f : Mor X Y) : S.Lifts f g := by
  obtain ⟨_,_,he,eq⟩ := h
  exact ⟨_,_,0,he,by rw [eq, Mor.zero_seq]⟩

theorem Null.post (h : S.Null f) (g : Mor Y Z) : S.Null (f ≫ₐ g) := by
  obtain ⟨_,_,he,eq⟩ := h
  exact ⟨_,_,he,by rw [← Mor.seq_assoc,eq,Mor.zero_seq]⟩

theorem Lifts.pre (h : S.Lifts f g) (a : Mor W Z) : S.Lifts f (a ≫ₐ g) := by
  obtain ⟨_,_,b,he,hb⟩ := h
  obtain ⟨_,_,c,he',hc⟩ := S.base he a
  exact ⟨_,_,c ≫ₐ b,he',by rw [Mor.seq_assoc,hb,← Mor.seq_assoc,hc,Mor.seq_assoc]⟩

theorem lifts_pre_iff {a : Mor W Z} (ha : S.cov a) :
    S.Lifts f (a ≫ₐ g) ↔ S.Lifts f g := by
  refine ⟨?_,fun h => h.pre a⟩
  rintro ⟨_,_,b,he,hb⟩
  exact ⟨_,_,b,S.seq he ha,by rw [hb, Mor.seq_assoc]⟩

theorem Null.pre (h : S.Null f) (a : Mor W X) : S.Null (a ≫ₐ f) := by
  rw [← S.zero_lifts_iff X] at h ⊢
  exact h.pre a

theorem null_pre_iff {a : Mor W X} (ha : S.cov a) :
    S.Null (a ≫ₐ f) ↔ S.Null f := by
  rw [← S.zero_lifts_iff X, lifts_pre_iff ha, zero_lifts_iff]

theorem Lifts.sub {g' : Mor Z Y} (h : S.Lifts f g) (h' : S.Lifts f g') :
    S.Lifts f (g - g') := by
  obtain ⟨_,e,b,he,hb⟩ := h
  obtain ⟨_,d,c,hd,hc⟩ := h'.pre e
  exact ⟨_,_,d ≫ₐ b - c,S.seq hd he,by
    rw [Mor.sub_seq,hc,Mor.seq_assoc,hb,Mor.seq_sub,Mor.seq_assoc,Mor.seq_assoc]⟩

theorem Null.sub {g : Mor X Y} (h : S.Null f) (h' : S.Null g) : S.Null (f - g) := by
  rw [← S.zero_lifts_iff X] at h h' ⊢
  exact h.sub h'

namespace Realizes

variable {M : ModelA C} (hm : S.Realizes M)
include hm

theorem lifts_iff (f : Mor X Y) (g : Mor Z Y) :
    (∀ z, ∃ x, M.act f x = M.act g z) ↔ S.Lifts f g := by
  have h := hm (0 : Mor Z Z) g f
  simp only [ModelA.act_zero, Mor.seq_zero, forall_const] at h
  rw [h]
  exact ⟨fun hs => by simpa only [Mor.aid_seq] using hs Z (aid Z),
    fun hs _ a => hs.pre a⟩

theorem surj_iff (f : Mor X Y) : Function.Surjective (M.act f) ↔ S.cov f := by
  have h := hm.lifts_iff f (aid Y)
  simp only [ModelA.act_aid] at h
  refine h.trans ⟨?_, fun hf => S.base hf _⟩
  rintro ⟨_,_,b,he,hb⟩
  exact S.cancel (f := b) (by rw [hb,Mor.seq_aid]; exact he)

theorem null_iff (f : Mor X Y) : (∀ x, M.act f x = 0) ↔ S.Null f := by
  rw [← S.zero_lifts_iff Y, ← hm.lifts_iff]
  simp [eq_comm (a := (0 : M.El Y))]

theorem faithful
    (hepi : ∀ {A B D} (e : Mor A B), S.cov e → ∀ g : Mor B D, e ≫ₐ g = 0 → g = 0)
    {g : Mor X Y} (h : ∀ x, M.act f x = M.act g x) : f = g := by
  obtain ⟨_,e,he,hfg⟩ := (hm.null_iff (f-g)).mp (by simp [h])
  exact sub_eq_zero.mp (hepi e he _ hfg)

/-- The kernel of g is contained in the range of f iff every test element lifts locally. -/
theorem ker_iff (f : Mor X Y) (g : Mor Y Z) :
    (∀ y, M.act g y = 0 → ∃ x, M.act f x = y) ↔
    (∀ (W : C) (a : Mor W Y), a ≫ₐ g = 0 → S.Lifts f a) := by
  simpa using hm g (aid Y) f

/-- Weak kernels give exactness. -/
theorem ker (f : Mor X Y) (g : Mor Y Z)
    (hz : f ≫ₐ g = 0)
    (hk : ∀ (W : C) (a : Mor W Y), a ≫ₐ g = 0 → ∃ b, b ≫ₐ f = a) (y) :
    M.act g y = 0 ↔ ∃ x, M.act f x = y := by
  refine ⟨(hm.ker_iff f g).mpr ?_ y, ?_⟩
  · intro V a h
    obtain ⟨b,hb⟩ := hk V a h
    exact S.lifts_of_factor b hb
  · rintro ⟨x,rfl⟩
    rw [← ModelA.act_seq,hz,ModelA.act_zero]

end Realizes
end OAI.NumberTheory.Langlands.Covers
