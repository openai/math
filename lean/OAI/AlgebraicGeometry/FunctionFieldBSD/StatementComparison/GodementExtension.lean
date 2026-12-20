module

public import OAI.NumberTheory.Transcendence.Deep.Kummer.Torsor
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-!
# Godement 1-cocycle as extension of ℤ
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison

open OAI.NumberTheory.Transcendence Site

variable {S : Site} {A : AbSh S}

structure Dress (A : AbSh S) where
  k : A.D1
  ok : A.δ1 k = 0

namespace Dress

variable (t : Dress A)

def sheets (n : ℤ) :=
  A.torsor (n • t.k) (by rw [map_zsmul, t.ok, smul_zero])

lemma coact (n : ℤ) (p) (a) :
    (t.sheets n).coact p a = A.sheets.coact p a + n • t.k p :=
  A.coact_torsor _ _ p a

def δ (p : S.pt) (a : A.stalk p × ℤ) : G (fun q => A.stalk q × ℤ) p :=
  G.map (fun _ x => (x, a.2)) ((t.sheets a.2).coact p a.1)

lemma valid : G.IsCoaction t.δ where
  counit p x := by rw [δ, G.extract_map, Sheets.extract_coact]
  coassoc p x := by
    rw [δ, G.dup_map, Sheets.dup_coact, G.map_map, G.map_map]
    rfl

lemma plus (p : S.pt) (x y) : t.δ p (x + y) = t.δ p x + t.δ p y := by
  rcases x with ⟨a, n⟩
  rcases y with ⟨b, m⟩
  simp only [δ, Prod.fst_add, Prod.snd_add, coact]
  rw [Sheets.coact_add, add_smul, add_add_add_comm]
  generalize A.sheets.coact p a + n • t.k p = s
  generalize A.sheets.coact p b + m • t.k p = u
  induction s, u using G.inductionOn₂ with
  | _ => rw [← G.germ_add, G.map_germ, G.map_germ, G.map_germ, ← G.germ_add]; rfl

/-- Stalks A × ℤ; over n is the torsor of n times the given cocycle. -/
abbrev E : AbSh S where
  stalk p := .of (A.stalk p × ℤ)
  sheets := Sheets.ofCoalgebra t.δ t.valid
  additive := Sheets.additive_of_coact_add _ (by rw [Sheets.coact_ofCoalgebra]; exact t.plus)

lemma eqn : t.E.sheets.coact = t.δ := Sheets.coact_ofCoalgebra _ (h := t.valid)

def incl : A.Hom t.E where
  app _ := AddMonoidHom.inl _ _
  map := by
    rw [Sheets.map_iff_coact, t.eqn]
    intro p x
    change t.δ p (x, 0) = _
    simp only [δ, t.coact, zero_smul, add_zero]
    rfl

def proj : t.E.Hom (AbSh.const S ℤ) where
  app _ := AddMonoidHom.snd _ _
  map := by
    rw [Sheets.map_iff_coact, t.eqn]
    intro p x
    change (Sheets.const S ℤ).coact p x.2 = _
    rw [Sheets.coact_const, δ, G.map_map]
    generalize (t.sheets x.2).coact p x.1 = y
    induction y using G.inductionOn with
    | _ U s z => rw [G.map_germ, G.global_eq_germ _ z]; rfl

lemma ses : AbSh.ShortExact t.incl t.proj where
  inj _ _ _ h := congrArg Prod.fst h
  surj _ n := ⟨(0, n), rfl⟩
  exact p y := ⟨fun h => ⟨y.1, Prod.ext rfl h.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩

lemma connecting : t.incl.Connecting t.proj (fun _ => (1 : ℤ)) (-t.k) := by
  refine ⟨fun _ => (0, 1), rfl, funext fun p => ?_⟩
  rw [map_neg, Pi.neg_apply, AbSh.Hom.d1_apply, AbSh.δ0_apply, t.eqn]
  simp only [δ, t.coact, Sheets.coact_zero, one_smul, zero_add]
  generalize t.k p = z
  induction z using G.inductionOn with
  | _ U s x =>
    rw [G.map_germ, G.map_germ, G.global_eq_germ _ x, ← G.germ_neg, ← G.germ_sub]
    refine congrArg (G.germ · x) (funext fun q => funext fun y => ?_)
    change - (s q y, 0) = (0, (1:ℤ)) - _
    exact Prod.ext (zero_sub _).symm ((show -(0:ℤ)=0 from neg_zero).trans (sub_self (1:ℤ)).symm)

lemma class_eq (s : (AbSh.const S ℤ).Sections) (h : ∀ p, s.app p () = (1 : ℤ)) :
    t.ses.conn (j := 1) (i := 0) rfl ((AbSh.const S ℤ).hZero s) = - A.clLow t.k := by
  rw [t.ses.conn_connecting s (-t.k) (by simpa only [h] using t.connecting)]
  rw [eq_neg_iff_add_eq_zero, ← AbSh.clLow_add _ t.ok, neg_add_cancel]
  · exact (AbSh.clLow_eq_zero (map_zero _)).mpr ⟨0, map_zero _⟩
  · rw [map_neg, t.ok, neg_zero]

/-- Lift from a primitive over a chart. -/
lemma good {U : S.Obj} (x : A.D0) (h : ∀ p, S.ptOver U p → A.δ0 x p = t.k p) :
    t.E.sheets.Good (U := U) (fun p _ => (x p, 1)) := by
  rw [Sheets.good_iff_coact, t.eqn]
  intro p y
  simp only [δ, t.coact, one_smul]
  rw [← h p y, AbSh.δ0_apply, add_sub_cancel, G.global_eq_germ _ y, G.map_germ]

end Dress
end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
