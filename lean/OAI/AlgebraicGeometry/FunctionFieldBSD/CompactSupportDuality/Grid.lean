module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Exact

/-!
# Double connecting map (3 × 3 lemma)

A variant of the anticommutation of horizontal and vertical boundaries.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx.ShortExact

variable {A : Cx} {B : Cx} {C : Cx}
variable {D : Cx} {E : Cx} {F : Cx}
variable {G : Cx} {H : Cx} {I : Cx} {J : Cx}
variable {a : A ⟶ₖ B} {b : B ⟶ₖ C} {g : G ⟶ₖ H} {h : H ⟶ₖ I}
variable {u : A ⟶ₖ D} {v : D ⟶ₖ G} {p : B ⟶ₖ E} {q : E ⟶ₖ H}
variable {r : C ⟶ₖ F} {s : F ⟶ₖ J}

/--
Rows A B C (short exact), D E F (complex), G H I (short exact).
Columns short exact, using J instead of I at bottom right and an additional map I → J.
-/
lemma double_δ
    (top : ShortExact a b) (bot : ShortExact g h)
    (L : ShortExact u v) (M : ShortExact p q) (R : ShortExact r s)
    (d : D ⟶ₖ E) (t : E ⟶ₖ F) (f : I ⟶ₖ J)
    (hul : d.comp u = p.comp a)
    (hur : t.comp p = r.comp b)
    (hll : q.comp d = g.comp v)
    (hlr : s.comp t = (f.comp h).comp q)
    (hz : t.comp d = 0)
    {i j k : ℤ} (hij : i+1=j) (hjk : j+1=k) (x : I.H i) :
    L.δ hjk (bot.δ hij x) = -(top.δ hjk (R.δ hij (f.H i x))) := by
  obtain ⟨xH,xG,exG,rfl⟩ := bot.lift_class hij x
  obtain ⟨xE,rfl⟩ := M.surj i xH
  obtain ⟨xD,xA,rfl,exA⟩ := L.lift_cycle hjk (bot.cycle_of_lift hij exG)
  obtain ⟨xB,eB⟩ := (M.exact j (E.d hij xE - d.f j xD)).mp (by
    rw [map_sub, ← q.comm, ← exG, sub_eq_zero]
    exact congrArg (fun m => m.f j xD) hll.symm)
  have topB : a.f k (-xA) = B.d hjk xB := by
    apply M.inj
    rw [← p.comm, eB, map_sub, d_d, zero_sub, d.comm, ← exA, map_neg, map_neg]
    exact congrArg (fun m => -m.f k xA) hul.symm
  have rightB : r.f j (b.f j xB) = F.d hij (t.f i xE) := by
    calc
      _ = t.f j (p.f j xB) := congrArg (fun m => m.f j xB) hur.symm
      _ = _ := by
        rw [eB, map_sub, t.comm, sub_eq_self]
        exact congrArg (fun m => m.f j xD) hz
  have he : f.f i (h.f i (q.f i xE)) = s.f i (t.f i xE) :=
    congrArg (fun m => m.f i xE) hlr.symm
  rw [bot.δ_cl hij exG, L.δ_cl hjk exA, f.H_cl (bot.cycle_g_of_lift hij exG), he,
    R.δ_cl hij rightB, top.δ_cl hjk topB, cl_neg (L.cycle_of_lift hjk exA), neg_neg]

end OAI.NumberTheory.Transcendence.Cx.ShortExact
