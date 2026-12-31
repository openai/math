module

public import OAI.NumberTheory.Langlands.Cospan
public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosedBasic

/-!
# Free systems and transfer

Presented predicates form the least subsystem. A homomorphism from a free
system exists iff all its inclusions between presented predicates transfer.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} {X Y : C}

namespace RawPP

section Raw

variable {S T : RawPP C}

theorem Closed.ppair (U : S.Closed) {Z : C} (f : Mor X Y) (g : Mor Z Y) :
    U.mem (S.ppair f g) :=
  U.pre _ (U.map _ U.top)

theorem Presented.mem {p : S.pred X} (hp : S.Presented p) (U : S.Closed) : U.mem p := by
  obtain ⟨_,_,_,_,rfl⟩ := hp
  exact U.ppair ..

theorem Hom.surj_of_presented (h : S.Hom T) {q : T.pred X} (hq : T.Presented q) :
    ∃ p, h p = q := by
  obtain ⟨_,_,_,_,rfl⟩ := hq
  exact ⟨_, h.app_ppair ..⟩

theorem Hom.surjective_of_free (h : S.Hom T) (ht : T.Free) :
    Function.Surjective (h.app (X := X)) :=
  fun q => h.surj_of_presented (ht q)

theorem Free.of_surjective (hs : S.Free) (h : S.Hom T)
    (hh : ∀ {X}, Function.Surjective (h.app (X := X))) : T.Free := by
  intro X q
  obtain ⟨p,rfl⟩ := hh q
  exact (hs p).mapHom h

theorem Hom.presented_iff (h : S.Hom T) (hh : Function.Injective (h.app (X := X)))
    {p : S.pred X} : T.Presented (h p) ↔ S.Presented p := by
  refine ⟨?_, fun hp => hp.mapHom h⟩
  rintro ⟨_,_,f,g,he⟩
  exact ⟨_,_,f,g, hh ((h.app_ppair ..).trans he)⟩

theorem Free.of_injective (ht : T.Free) (h : S.Hom T)
    (hh : ∀ {X}, Function.Injective (h.app (X := X))) : S.Free :=
  fun _ => (h.presented_iff hh).mp (ht _)

/-- Every inclusion between pp pairs in S also holds in T. -/
def Transfers (S T : RawPP C) : Prop :=
  ∀ {X} (p q : Cospan X), p.eval S ≤ q.eval S → p.eval T ≤ q.eval T

theorem Transfers.eq (h : S.Transfers T) {p q : Cospan X} (he : p.eval S = q.eval S) :
    p.eval T = q.eval T :=
  le_antisymm (h p q he.le) (h q p he.ge)

theorem Hom.transfers (h : S.Hom T) : S.Transfers T :=
  fun _ _ he => by simpa only [h.app_eval] using h.mono he

end Raw

section PP

variable {S T : PP C}

namespace Presented

theorem top (S : PP C) (X : C) : S.Presented (⊤ : S.pred X) :=
  presented_iff.mpr ⟨_, Cospan.eval_top S X⟩

theorem bot (S : PP C) (X : C) : S.Presented (⊥ : S.pred X) :=
  presented_iff.mpr ⟨_, Cospan.eval_bot S X⟩

variable {p q : S.pred X}

theorem inf (hp : S.Presented p) (hq : S.Presented q) : S.Presented (p ⊓ q) := by
  obtain ⟨a,rfl⟩ := presented_iff.mp hp
  obtain ⟨b,rfl⟩ := presented_iff.mp hq
  exact presented_iff.mpr ⟨_, Cospan.eval_inf S a b⟩

theorem sup (hp : S.Presented p) (hq : S.Presented q) : S.Presented (p ⊔ q) := by
  obtain ⟨a,rfl⟩ := presented_iff.mp hp
  obtain ⟨b,rfl⟩ := presented_iff.mp hq
  exact presented_iff.mpr ⟨_, Cospan.eval_sup S a b⟩

theorem map (hp : S.Presented p) (f : Mor X Y) : S.Presented (S.map f p) := by
  obtain ⟨a,rfl⟩ := presented_iff.mp hp
  exact presented_iff.mpr ⟨_, Cospan.eval_map S a f⟩

theorem pre (hp : S.Presented p) (f : Mor Y X) : S.Presented (S.pre f p) := by
  obtain ⟨a,rfl⟩ := presented_iff.mp hp
  exact presented_iff.mpr ⟨_, Cospan.eval_pre S a f⟩

end Presented

theorem Free.nonempty_hom_iff (hs : S.Free) :
    Nonempty (S.Hom T.toRawPP) ↔ S.Transfers T := by
  refine ⟨fun ⟨h⟩ => h.transfers, fun ht => ?_⟩
  let k {X} (p : S.pred X) := (hs.exists_eval p).choose.eval T
  have hk {X : C} (a : Cospan X) : k (a.eval S) = a.eval T :=
    ht.eq (hs.exists_eval (a.eval S)).choose_spec
  exact ⟨{
    app := k
    app_top {_} := by rw [← Cospan.eval_top, hk, Cospan.eval_top]
    app_bot {_} := by rw [← Cospan.eval_bot, hk, Cospan.eval_bot]
    app_sup p q := by
      obtain ⟨a,rfl⟩ := hs.exists_eval p
      obtain ⟨b,rfl⟩ := hs.exists_eval q
      rw [← Cospan.eval_sup, hk, hk, hk, Cospan.eval_sup]
    app_inf p q := by
      obtain ⟨a,rfl⟩ := hs.exists_eval p
      obtain ⟨b,rfl⟩ := hs.exists_eval q
      rw [← Cospan.eval_inf, hk, hk, hk, Cospan.eval_inf]
    app_map f p := by
      obtain ⟨a,rfl⟩ := hs.exists_eval p
      rw [← Cospan.eval_map, hk, hk, Cospan.eval_map]
    app_pre f p := by
      obtain ⟨a,rfl⟩ := hs.exists_eval p
      rw [← Cospan.eval_pre, hk, hk, Cospan.eval_pre]
  }⟩

noncomputable def Free.hom (hs : S.Free) (ht : S.Transfers T) : S.Hom T :=
  Classical.choice (hs.nonempty_hom_iff.mpr ht)

/-- Naturality inequality for presented predicates. -/
theorem Presented.natural {D : Ac} {F G : AF C D} {R : PP D}
    {p : S.pred X} (hp : S.Presented p) (α : AT F G)
    (h : S.Hom (R.pull F)) (k : S.Hom (R.pull G)) :
    R.map (α.app X) (h p) ≤ k p := by
  obtain ⟨Y,Z,f,g,rfl⟩ := hp
  rw [h.app_ppair, k.app_ppair]
  change R.map _ (R.ppair (F.map f) (F.map g)) ≤ R.ppair (G.map f) (G.map g)
  simp only [pp_chase]
  rintro _ ⟨x, ⟨z,hz⟩, rfl⟩
  exact ⟨R.model.act (α.app Z) z, by
    rw [← ModelA.act_seq, ← ModelA.act_seq, ← α.natural, ← α.natural,
      ModelA.act_seq, ModelA.act_seq, hz]⟩

end PP
end RawPP

namespace PP

variable (S : PP C)

/-- Subsystem of presented predicates. -/
def coreClosed : S.Closed where
  mem := S.Presented
  top := .top ..
  bot := .bot ..
  inf := .inf
  sup := .sup
  map f _ hp := hp.map f
  pre f _ hp := hp.pre f

theorem coreClosed_eq_bot : S.coreClosed = ⊥ :=
  le_bot_iff.mp fun _ _ hp => RawPP.Presented.mem hp _

theorem mem_bot_iff {p : S.pred X} : (⊥ : S.Closed).mem p ↔ S.Presented p := by
  rw [← coreClosed_eq_bot]
  rfl

theorem free_iff : S.Free ↔ (⊥ : S.Closed) = ⊤ := by
  rw [← top_le_iff]
  exact ⟨fun h _ p _ => S.mem_bot_iff.mpr (h p),
    fun h _ p => S.mem_bot_iff.mp (h (RawPP.Closed.mem_top p))⟩

def corePP : PP C := S.coreClosed.pp

def coreIncl : S.corePP.Hom S := S.coreClosed.incl

theorem coreIncl_injective : Function.Injective (S.coreIncl.app (X := X)) :=
  S.coreClosed.incl_injective

theorem corePP_free : S.corePP.Free :=
  fun p => (S.coreIncl.presented_iff S.coreIncl_injective).mp p.property

end PP
end OAI.NumberTheory.Langlands
