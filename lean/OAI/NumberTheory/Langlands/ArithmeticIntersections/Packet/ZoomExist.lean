module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ULApart
import OAI.NumberTheory.Langlands.CutsGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomSpace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZRank.ZoomScalar
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Factor

/-!
# Existence of magnifications
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

namespace ZoomExist

variable {S : Space} {a : Mat}

lemma bdd (p : (zSeq S).pred a) : ZRank.Bdd fun i => S.len (p i) :=
  ZRank.bdd_of_bounds (.of_forall fun _ => S.strict.mono bot_le) (.of_forall fun _ => S.strict.mono le_top)

def len (S : Space) (k : ℕ) : (zSeq S).Length (ZRank k) where
  val p := ZRank.cls k fun i => S.len (p i)
  bot {a} := by change ZRank.cls _ (fun _ => S.len (⊥ : S.pred a)) = _; simp
  add f p := by
    rw [← ZRank.cls_add (bdd _) (bdd _)]
    exact congrArg _ (funext fun i => S.len.add _ _)

lemma mono {k : ℕ} : (len S k).Mono :=
  fun _ p q h => ZRank.cls_le (bdd p) (bdd q) (.of_forall fun i => S.strict.mono (h i))

variable {k : ℕ} {T : RankPP Mat (ZRank k)} (Q : RankQuot (len S k) T)

lemma len_eq (p : (zSeq S).pred a) :
    T.len (Q p) = ZRank.cls k (fun i => S.len (p i)) := Q.len_app p


def proj (i : ZIdx) : (zSeq S).Hom S :=
  RawPP.proj (fun _ => S.toRawPP) i

def perm (g : Sym) : (zSeq S).Hom (zSeq S) :=
  RawPP.Hom.pi fun i => (S.rename g).comp (proj i)

lemma len_perm (g : Sym) (p : (zSeq S).pred a) :
    T.len (Q (perm g p)) = T.len (Q p) := by
  rw [len_eq, len_eq]
  exact congrArg _ (funext fun i => S.len_smul _ _)

lemma exists_rename (g : Sym) :
    ∃ r : T.Hom T, ∀ ⦃a⦄ (p : (zSeq S).pred a), r (Q p) = Q (fun i => g • p i) :=
  exists_factor Q.toHom (Q.toHom.comp (perm g)) id (fun _ => Q.surj) (fun _ => len_perm Q g _)

def rename (g : Sym) : T.Hom T := (exists_rename Q g).choose

lemma rename_app (g : Sym) (p : (zSeq S).pred a) :
    rename Q g (Q p) = Q (fun i => g • p i) :=
  (exists_rename Q g).choose_spec p

def mobile : MobilePP (ZRank k) where
  toRankPP := T
  len_one := by
    rw [← Q.app_top, len_eq]
    change ZRank.cls k (fun _ => S.len (⊤ : S.pred Mat.one)) = _
    rw [ZRank.cls_const, S.len_one, map_one]
  rename := rename Q


  rename_one p := by obtain ⟨p,rfl⟩ := Q.surj p; simp [rename_app]
  rename_mul g h {_} p := by obtain ⟨p,rfl⟩ := Q.surj p; simp [rename_app, mul_smul]
  len_rename g {_} p := by obtain ⟨p,rfl⟩ := Q.surj p; rw [rename_app]; exact len_perm Q g p

variable {b : Mat}

/-- Show multiplicative length using representatives which are apart termwise. -/
lemma mul (p : (zSeq S).pred a) (q : (zSeq S).pred b)
    (h : ∀ i, Apart (p i) (q i)) :
    T.len (T.rect (Q p) (Q q)) = T.len (Q p) * T.len (Q q) := by
  rw [← Q.app_rect, len_eq, len_eq, len_eq, ← ZRank.cls_mul (bdd p) (bdd q)]
  refine congrArg _ (funext fun i => ?_)
  rw [← S.len_rect _ _ (h i)]
  exact congrArg _ ((proj i).app_rect p q)

lemma supports {r} (p : (zSeq S).pred a) (hp : ∀ i, Supports r (p i)) :
    Supports (X := (mobile Q).pred a) r (Q p) := by
  intro g hg
  exact (rename_app Q g p).trans (congrArg _ (funext fun i => hp i g hg))

lemma mul_move (p : (zSeq S).pred a) (q : (zSeq S).pred b) (g h : Sym)
    (hp : rename Q g (Q p) = Q p) (hq : rename Q h (Q q) = Q q)
    (ha : ∀ i, Apart (g • p i) (h • q i)) :
    T.len (T.rect (Q p) (Q q)) = T.len (Q p) * T.len (Q q) := by
  rw [← hp, ← hq, rename_app, rename_app]
  exact mul Q _ _ ha


open Cardinal

lemma small : #ZIdx ≤ 𝔠 := mk_le_aleph0.trans aleph0_le_continuum

lemma hasLocal : (mobile Q).HasLocal := by
  intro a x
  obtain ⟨p,rfl⟩ := Q.surj x
  obtain ⟨r,hr,hp⟩ := RawSpace.exists_joint_support (S := fun _ => S) small p
  exact ⟨r,hr,supports Q p hp⟩

lemma hasRectLen : (mobile Q).HasRectLen := by
  intro a b x y h
  obtain ⟨p,rfl⟩ := Q.surj x
  obtain ⟨q,rfl⟩ := Q.surj y
  obtain ⟨g,h,hg,hh,ha⟩ := h.rename_family (S := fun _ => S) small p q
  exact mul_move Q p q g h hg hh ha

def data : ZoomData S k where
  space := { mobile Q with exists_local := hasLocal Q, len_rect := hasRectLen Q }
  cls := Q.toHom
  surj := Q.surj
  len := len_eq Q
  rename := rename_app Q

lemma exists_zoom [RankQuotients.{0}] : Zoom where
  exists_data S k := by
    obtain ⟨T,⟨Q⟩⟩ := (mono (S := S) (k := k)).exists_quot
    exact ⟨data Q⟩

end ZoomExist

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
