module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure
public import OAI.NumberTheory.Langlands.BlochKato.Kit.ViewsAPI
public import OAI.NumberTheory.Langlands.BlochKato.Site
import OAI.NumberTheory.Langlands.BlochKato.Kit.ViewsClose
import OAI.NumberTheory.Langlands.BlochKato.SiteClose
import OAI.NumberTheory.Langlands.BlochKato.Cart.WindowBuild

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Closed

scoped instance window [Fam.SweepAPI] : Cart.WindowAPI := by
  exact Cart.windowAPI

scoped instance views [Fam.SweepAPI] [StabilizeAPI] : Kit.ViewsAPI := by
  exact Kit.viewsAPI

scoped instance site [Fam.SweepAPI] [StabilizeAPI] : Kit.SiteAPI := by
  exact Kit.siteAPI

end OAI.NumberTheory.Langlands.BlochKato.Section.Closed
